import EffectiveSubspace.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import RationalAbc.Auxiliary.Calculus
import RationalAbc.Auxiliary.Frames
import RationalAbc.Weights.DegreeBound
import RationalAbc.Weights.Filtration
import RationalAbc.Weights.Geometric
import RationalAbc.Weights.Kernel
import RationalAbc.Weights.LevelBound

/-!
# Linear Form Reduction and Auxiliary Polynomials in Multiple Slots

Standalone reading edition of the `P.M89810` and `P.M44472` subtrees from project 11:
- `P.M89119` (lines 10–194) and underlying `Q.M*` support: weighted counting margin for
  multiple-slot Witt polynomial frames
- `P.M89810` (lines 12–403): existence of a weighted-homogeneous auxiliary polynomial
  for linear form reduction (`frameAuxiliaryPolySpec : FrameAuxiliaryPolySpec`)
- `P.M94782` (lines 12–265): Witt derivative head-exponent lower bounds under the monomial
  shift family (`monomialShiftDerivativeSpec : MonomialShiftDerivativeSpec`)
- `P.M44472` (lines 12–251): Witt derivative slot-weight lower bounds after a frame change
  (`frameDerivativeSpec : FrameDerivativeSpec`)
-/

open scoped ENNReal BigOperators Polynomial
open MvPolynomial hiding totalDegree
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Derivatives under Monomial Shift and Frame Change (`P.M94782`, `P.M44472`) -/

section Derivatives

-- Project 11 · P.M94782 · lines 12–20
private abbrev ShiftTargetPoly (K : Type) [Field K] (m N : ℕ) : Type :=
  WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1

private abbrev FrameCoeffPoly (K : Type) [Field K] (m N : ℕ) : Type :=
  WittCoordinatePolynomial (ShiftTargetPoly K m N) fun _ : Fin N => m + 1

private def headCoord (m N : ℕ) : WittCoordIdx fun _ : Fin (N + 1) => m + 1 :=
  ⟨(0, 0), Nat.succ_pos m⟩

private def slotPowerSum (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : WittCoordIdx dep => p ^ v.1.2) I

private def weightedSlotPowerSum (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ)
    (I : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : WittCoordIdx dep => s v.1.1 * p ^ v.1.2) I

private abbrev FramePolyX (K : Type) [Field K] (m N : ℕ) : Type :=
  Polynomial (WittCoordinatePolynomial K fun _ : Fin N => m + 1)

private abbrev FramePolyXVars (K : Type) [Field K] (m N : ℕ) : Type :=
  WittCoordinatePolynomial (FramePolyX K m N) fun _ : Fin N => m + 1

section PolyHelpers
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M94782 · lines 24–39
private theorem slotPowerSum_eq_indexWeight {ι : Type} {m : ℕ}
    (a : WittMultiIndex fun _ : ι => m + 1) :
    (slotPowerSum p a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [slotPowerSum, indexWeight]
  | add a b ha hb =>
    have h1 : slotPowerSum p (a + b) = slotPowerSum p a + slotPowerSum p b := map_add _ _ _
    have h2 : indexWeight p 1 (a + b) = indexWeight p 1 a + indexWeight p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [slotPowerSum, indexWeight, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul,
      Pi.one_apply, one_mul, coordWeight]
    push_cast
    field_simp
    ring

-- Project 11 · P.M44472 · lines 63–79
private theorem weightedSlotPowerSum_eq_indexWeight {ι : Type} {m : ℕ} (s : ι → ℕ)
    (a : WittMultiIndex fun _ : ι => m + 1) :
    (weightedSlotPowerSum p s a : ℝ) = indexWeight p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [weightedSlotPowerSum, indexWeight]
  | add a b ha hb =>
    have h1 : weightedSlotPowerSum p s (a + b) = weightedSlotPowerSum p s a + weightedSlotPowerSum p s b :=
      map_add _ _ _
    have h2 : indexWeight p (fun l => (s l : ℝ)) (a + b) =
        indexWeight p (fun l => (s l : ℝ)) a + indexWeight p (fun l => (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [weightedSlotPowerSum, indexWeight, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul,
      coordWeight]
    push_cast
    field_simp
    ring

-- Project 11 · P.M94782 · lines 41–61
private theorem evalWitt_teichmuller_const_mul {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B]
    [Algebra K B] (c : B) (J : WittMultiIndex dep) :
    evalWitt K dep (fun l => WittVector.teichmuller p (C c : WittCoordinatePolynomial B dep) *
        wittVariables p dep B l) (monomial J 1) =
      C (c ^ slotPowerSum p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [slotPowerSum]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : WittCoordinatePolynomial K dep) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : WittCoordinatePolynomial B dep) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    have hw : slotPowerSum p (a + b) = slotPowerSum p a + slotPowerSum p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, evalWitt_X]
    rw [teichmuller_mul_coeff, Coord.coeff_index]
    simp only [slotPowerSum, Finsupp.weight_single, smul_eq_mul]
    ring

-- Project 11 · P.M44472 · lines 27–62
private theorem evalWitt_teichmuller_pow_mul {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B]
    [Algebra K B] (τ : B) (s : ι → ℕ) (V : WittFamily p ι B) (a : WittMultiIndex dep) :
    evalWitt K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ weightedSlotPowerSum p s a * evalWitt K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [weightedSlotPowerSum]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : WittCoordinatePolynomial K dep) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    have hw : weightedSlotPowerSum p s (a + b) =
        weightedSlotPowerSum p s a + weightedSlotPowerSum p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, evalWitt_X]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, teichmuller_mul_coeff]
    simp only [weightedSlotPowerSum, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
private theorem evalWitt_wittVariables_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B]
    [Algebra K B] (a : WittMultiIndex dep) :
    evalWitt K dep (wittVariables p dep B) (monomial a 1 : WittCoordinatePolynomial K dep) =
      monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : WittCoordinatePolynomial K dep) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : WittCoordinatePolynomial B dep) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, evalWitt_X, Coord.coeff_index]

-- Project 11 · P.M94782 · lines 63–91
private theorem truncate_map_wittMatrixFamily {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (B : Matrix (Fin N) (Fin N) (WittVector p K)) (x : WittFamily p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (mapFamily (evalWitt K (fun _ : Fin N => m + 1) x :
            (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* S)
          (wittMatrixFamily p K m N B) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (B i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (evalWitt K (fun _ : Fin N => m + 1) x :
          (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* WittCoordinatePolynomial K fun _ : Fin N => m + 1) c) =
          WittVector.map (algebraMap K S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (evalWitt K (fun _ : Fin N => m + 1) x).commutes _
  simp only [mapFamily, wittMatrixFamily, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact truncate_eval_variables (dep := fun _ : Fin N => m + 1) (K := K) x j

private theorem truncate_map_monomialShiftFamily {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (e : Fin N → ℕ) (W : WittFamily p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (mapFamily (evalWitt K (fun _ : Fin (N + 1) => m + 1) W :
            (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →+* S)
          (monomialShiftFamily p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [mapFamily, monomialShiftFamily, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (truncate_eval_variables (dep := fun _ : Fin (N + 1) => m + 1) (K := K) W 0)
  · exact truncate_eval_variables (dep := fun _ : Fin (N + 1) => m + 1) (K := K) W i.succ

private def evalXShift (m N : ℕ) (j : Fin N) : WittFamily p (Fin N) (FramePolyX K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : FramePolyX K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    mapFamily ((Polynomial.CAlgHom :
        (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →ₐ[K] FramePolyX K m N) :
      (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* FramePolyX K m N)
      (wittVariables p (fun _ : Fin N => m + 1) K) l

-- Project 11 · P.M44472 · lines 81–112
private theorem evalXShift_monomial {m N : ℕ} (j : Fin N)
    (b : WittMultiIndex fun _ : Fin N => m + 1) (r : K) :
    evalWitt K _ (evalXShift (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) *
        Polynomial.X ^ weightedSlotPowerSum p (Pi.single j 1 : Fin N → ℕ) b := by
  have h1 : (monomial b r : WittCoordinatePolynomial K fun _ : Fin N => m + 1) =
      C r * monomial b 1 := by
    rw [C_mul_monomial, mul_one]
  have h2 : evalWitt K _ (evalXShift (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ weightedSlotPowerSum p (Pi.single j 1 : Fin N → ℕ) b *
        evalWitt K _ (mapFamily ((Polynomial.CAlgHom :
            (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →ₐ[K] FramePolyX K m N) :
          (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* FramePolyX K m N)
          (wittVariables p (fun _ : Fin N => m + 1) K)) (monomial b 1) :=
    evalWitt_teichmuller_pow_mul (p := p) (K := K) (B := FramePolyX K m N) _ _ _ _
  have h3 : evalWitt K _ (evalXShift (p := p) (K := K) m N j) (C r) =
      algebraMap K (FramePolyX K m N) r :=
    (evalWitt K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← map_evalWitt, evalWitt_variables, Polynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

private theorem coeff_evalXShift {m N : ℕ} (j : Fin N)
    (R : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (a : WittMultiIndex fun _ : Fin N => m + 1) :
    (Polynomial.coeff (evalWitt K _ (evalXShift (p := p) (K := K) m N j) R)
      (weightedSlotPowerSum p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [evalXShift_monomial, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end PolyHelpers

-- Project 11 · P.M94782 · lines 95–264
theorem monomialShiftDerivativeSpec : MonomialShiftDerivativeSpec := by
  intro p _ K _ _ N r₁ m c B e P σ hBdet he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : ShiftTargetPoly K m N := X (headCoord m N) with ht
  set Q : ShiftTargetPoly K m N :=
    evalWitt K _ (monomialShiftFamily p K m N e) (evalWitt K _ (wittMatrixFamily p K m N B) P)
    with hQdef
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (headCoord m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [headExponentAtLeast, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : ShiftTargetPoly K m N →ₐ[K] FrameCoeffPoly K m N := IsScalarTower.toAlgHom K _ _
  have hι₀C : ∀ b, ι₀ b = C b := fun _ => rfl
  set U0 : WittVector p (FrameCoeffPoly K m N) :=
    WittVector.map (ι₀ : ShiftTargetPoly K m N →+* FrameCoeffPoly K m N)
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0) with hU0
  set Urest : Fin N → WittVector p (FrameCoeffPoly K m N) := fun j =>
    WittVector.map (ι₀ : ShiftTargetPoly K m N →+* FrameCoeffPoly K m N)
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K j.succ)
  set τ : WittVector p (FrameCoeffPoly K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set Bmat : Matrix (Fin N) (Fin N) (WittVector p (FrameCoeffPoly K m N)) :=
    B.map (WittVector.map (algebraMap K (FrameCoeffPoly K m N)))
  set ε : WittFamily p (Fin N) (FrameCoeffPoly K m N) :=
    wittVariables p (fun _ : Fin N => m + 1) (ShiftTargetPoly K m N)
  set ε' : Fin N → WittVector p (FrameCoeffPoly K m N) := Matrix.mulVec Bmat⁻¹ ε with hε'
  set Y : Fin N → WittVector p (FrameCoeffPoly K m N) := fun j =>
    Urest j + τ ^ ((m + 1) * (r₁ - e j)) * wittPseudoInv p (m + 1) U0 ^ e j * ε' j with hY
  set W : WittFamily p (Fin (N + 1)) (FrameCoeffPoly K m N) := Fin.cons U0 Y
  set η : WittFamily p (Fin N) (FrameCoeffPoly K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : FrameCoeffPoly K m N) *
      wittVariables p (fun _ : Fin N => m + 1) (ShiftTargetPoly K m N) l with hη
  set x0 : WittFamily p (Fin N) (FrameCoeffPoly K m N) :=
    mapFamily (evalWitt K (fun _ : Fin N => m + 1)
        (mapFamily (ι₀ : ShiftTargetPoly K m N →+* FrameCoeffPoly K m N)
          (monomialShiftFamily p K m N e)) :
        (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* FrameCoeffPoly K m N)
      (wittMatrixFamily p K m N B) with hx0
  have hU0coeff : U0.coeff 0 = ι₀ t := by
    rw [hU0, WittVector.map_coeff, ht]
    exact congrArg _ (Coord.coeff_index (headCoord m N))
  have hpInv : WittVector.truncate (m + 1) U0 *
      WittVector.truncate (m + 1) (wittPseudoInv p (m + 1) U0) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, truncate_eq_iff_lt]
    intro j hj
    rw [witt_pseudo_inv_spec p _ (m + 1) U0 j hj, hU0coeff, hτ]
  have hunit : IsUnit Bmat.det := by
    have h : Bmat.det = WittVector.map (algebraMap K (FrameCoeffPoly K m N)) B.det :=
      (RingHom.map_det _ B).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hBdet).map _
  have hinv : ∀ i, ∑ j, Bmat i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec Bmat ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have hYmul : ∀ j, WittVector.truncate (m + 1) (U0 ^ e j * Y j) =
      WittVector.truncate (m + 1) (U0 ^ e j * Urest j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have hRsplit : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have hτpow : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) U0 *
          WittVector.truncate (m + 1) (wittPseudoInv p (m + 1) U0)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [hpInv, ← pow_mul, ← pow_add, ← hRsplit]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [hτpow]
    ring
  have hτR : WittVector.teichmuller p (C (t ^ R) : FrameCoeffPoly K m N) = τ ^ R := by
    have h : (C (t ^ R) : FrameCoeffPoly K m N) = ι₀ t ^ R := by rw [hι₀C, map_pow]
    rw [h, map_pow]
  have htrunc : ∀ i, WittVector.truncate (m + 1)
      (mapFamily (evalWitt K (fun _ : Fin N => m + 1)
          (mapFamily (evalWitt K (fun _ : Fin (N + 1) => m + 1) W :
              ShiftTargetPoly K m N →+* FrameCoeffPoly K m N)
            (monomialShiftFamily p K m N e)) :
          (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* FrameCoeffPoly K m N)
        (wittMatrixFamily p K m N B) i) =
      WittVector.truncate (m + 1) ((x0 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (x0 i) =
        ∑ j, WittVector.truncate (m + 1) (Bmat i j) *
          WittVector.truncate (m + 1) (U0 ^ e j * Urest j) := by
      rw [hx0, truncate_map_wittMatrixFamily, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [mapFamily, monomialShiftFamily, map_mul, map_pow]
      rfl
    have hηi : η i = τ ^ R * ε i := by rw [hη, hτR]
    calc _ = ∑ j, WittVector.truncate (m + 1) (Bmat i j) *
            WittVector.truncate (m + 1) (U0 ^ e j * Y j) := by
          rw [truncate_map_wittMatrixFamily, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, truncate_map_monomialShiftFamily]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (Bmat i j) *
            WittVector.truncate (m + 1) (U0 ^ e j * Urest j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (Bmat i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hYmul j]
          ring
      _ = WittVector.truncate (m + 1) ((x0 + η) i) := by
          rw [Pi.add_apply, map_add, hz, hηi, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
            Finset.mul_sum]
          simp only [map_mul]
  have hG : evalWitt K (fun _ : Fin (N + 1) => m + 1) W Q =
      evalWitt K (fun _ : Fin N => m + 1) (x0 + η) P := by
    rw [hQdef, map_evalWitt, map_evalWitt]
    exact DFunLike.congr_fun (evalWitt_congr htrunc) P
  have hgen : evalWitt K (fun _ : Fin (N + 1) => m + 1) W
      (monomial (Finsupp.single (headCoord m N) k) 1) =
      C (monomial (Finsupp.single (headCoord m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, evalWitt_X]
    congr 1
  have hmemMap : evalWitt K (fun _ : Fin N => m + 1) (x0 + η) P ∈
      Ideal.map (C : ShiftTargetPoly K m N →+* FrameCoeffPoly K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (headCoord m N) k})) := by
    have hWmem : evalWitt K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : ShiftTargetPoly K m N →+* FrameCoeffPoly K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (headCoord m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (headCoord m N) k) 1 : ShiftTargetPoly K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (headCoord m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ hWmem
  have hx0D : ∀ J, evalWitt K (fun _ : Fin N => m + 1) x0 (wittDerivative p K J P) =
      ι₀ (evalWitt K _ (monomialShiftFamily p K m N e)
        (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K J P))) := by
    intro J
    rw [map_evalWitt ι₀ (monomialShiftFamily p K m N e), map_evalWitt]
  have hterm : ∀ J, evalWitt K (fun _ : Fin N => m + 1) x0 (wittDerivative p K J P) *
      evalWitt K _ η (monomial J 1) =
      monomial J (evalWitt K _ (monomialShiftFamily p K m N e)
          (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K J P)) *
        (t ^ R) ^ slotPowerSum p J) := by
    intro J
    rw [hx0D, hη, evalWitt_teichmuller_const_mul, hι₀C, ← mul_assoc, ← map_mul, C_mul_monomial,
      mul_one]
  have hcoeff : (evalWitt K (fun _ : Fin N => m + 1) (x0 + η) P).coeff I =
      evalWitt K _ (monomialShiftFamily p K m N e)
          (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K I P)) *
        (t ^ R) ^ slotPowerSum p I := by
    rw [evalWitt_add x0 η P (Finset.subset_insert I _), coeff_sum]
    simp only [hterm, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  have hcoeffMem := MvPolynomial.mem_map_C_iff.1 hmemMap I
  rw [hcoeff, mem_ideal_span_monomial_image] at hcoeffMem
  rw [headExponentAtLeast, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (headCoord m N) (R * slotPowerSum p I) ∈
      (evalWitt K _ (monomialShiftFamily p K m N e)
          (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K I P)) *
        (t ^ R) ^ slotPowerSum p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := hcoeffMem _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (headCoord m N) + R * slotPowerSum p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (headCoord m N) + ((m : ℝ) + 1) * r₁ * (indexWeight p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, slotPowerSum_eq_indexWeight, hR] at h
    push_cast at h
    linarith
  have hbound : ((m : ℝ) + 1) * r₁ * indexWeight p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * indexWeight p 1 I ≤ ((m : ℝ) + 1) * r₁ * c :=
          mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (headCoord m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hbound hp.le]

-- Project 11 · P.M44472 · lines 116–250
theorem frameDerivativeSpec : FrameDerivativeSpec := by
  intro p _ K _ _ N m B P δ c hBdet hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = indicatorWeight {j} := by
    funext l
    simp only [indicatorWeight, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : FramePolyX K m N →ₐ[K] FramePolyXVars K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have hι₂C : ∀ b, ι₂ b = C b := fun _ => rfl
  set Xvar : FramePolyXVars K m N := C Polynomial.X with hXvar
  set τ : WittVector p (FramePolyXVars K m N) := WittVector.teichmuller p Xvar with hτ
  set W0 : WittFamily p (Fin N) (FramePolyXVars K m N) :=
    mapFamily (ι₂ : FramePolyX K m N →+* FramePolyXVars K m N)
      (evalXShift (p := p) (K := K) m N j) with hW0
  set Bmat : Matrix (Fin N) (Fin N) (WittVector p (FramePolyXVars K m N)) :=
    B.map (WittVector.map (algebraMap K (FramePolyXVars K m N))) with hBmat
  set ε : WittFamily p (Fin N) (FramePolyXVars K m N) :=
    wittVariables p (fun _ : Fin N => m + 1) (FramePolyX K m N) with hε
  set ε' : Fin N → WittVector p (FramePolyXVars K m N) := Matrix.mulVec Bmat⁻¹ ε with hε'
  set η : WittFamily p (Fin N) (FramePolyXVars K m N) := fun l => τ * ε l with hη
  set x0 : WittFamily p (Fin N) (FramePolyXVars K m N) :=
    mapFamily (evalWitt K (fun _ : Fin N => m + 1) W0 :
        (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* FramePolyXVars K m N)
      (wittMatrixFamily p K m N B) with hx0
  set V : WittFamily p (Fin N) (FramePolyXVars K m N) := fun l =>
    WittVector.map (ι₂ : FramePolyX K m N →+* FramePolyXVars K m N)
        (mapFamily ((Polynomial.CAlgHom :
            (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →ₐ[K] FramePolyX K m N) :
          (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* FramePolyX K m N)
          (wittVariables p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : WittFamily p (Fin N) (FramePolyXVars K m N) := fun l =>
    τ ^ (Pi.single j 1 : Fin N → ℕ) l * V l with hW
  have hWx : ∀ l, W l = W0 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hW0, mapFamily, evalXShift, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, hι₂C, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit Bmat.det := by
    have h : Bmat.det = WittVector.map (algebraMap K (FramePolyXVars K m N)) B.det :=
      (RingHom.map_det _ B).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hBdet).map _
  have hinv : ∀ i, ∑ j', Bmat i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec Bmat ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have htrunc : ∀ i, WittVector.truncate (m + 1)
      (mapFamily (evalWitt K (fun _ : Fin N => m + 1) W :
          (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* FramePolyXVars K m N)
        (wittMatrixFamily p K m N B) i) =
      WittVector.truncate (m + 1) ((x0 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, hx0, truncate_map_wittMatrixFamily, truncate_map_wittMatrixFamily,
      ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [hBmat, Matrix.map_apply]
    ring
  have hG : evalWitt K _ W (evalWitt K _ (wittMatrixFamily p K m N B) P) =
      evalWitt K (fun _ : Fin N => m + 1) (x0 + η) P := by
    rw [map_evalWitt]
    exact DFunLike.congr_fun (evalWitt_congr htrunc) P
  have hWmem : evalWitt K _ W (evalWitt K _ (wittMatrixFamily p K m N B) P) ∈
      Ideal.span {Xvar ^ k} := by
    set Q := evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N B) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ weightedSlotPowerSum p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ indexWeight p (indicatorWeight {j}) a := by
        have h := hP j
        rw [weightAtLeast, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := weightedSlotPowerSum_eq_indexWeight (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have hWmono : evalWitt K _ W (monomial a 1) =
        Xvar ^ weightedSlotPowerSum p (Pi.single j 1 : Fin N → ℕ) a * evalWitt K _ V (monomial a 1) :=
      evalWitt_teichmuller_pow_mul Xvar _ V a
    rw [show (monomial a (Q.coeff a) : WittCoordinatePolynomial K fun _ : Fin N => m + 1) =
        C (Q.coeff a) * monomial a 1 by rw [C_mul_monomial, mul_one],
      map_mul, hWmono, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.mem_span_singleton_self _)))
  have hterm : ∀ J, evalWitt K (fun _ : Fin N => m + 1) x0 (wittDerivative p K J P) *
      evalWitt K _ η (monomial J 1) =
      monomial J (evalWitt K _ (evalXShift (p := p) (K := K) m N j)
          (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K J P)) *
        Polynomial.X ^ weightedSlotPowerSum p (fun _ : Fin N => 1) J) := by
    intro J
    have hηmono : evalWitt K _ η (monomial J 1) =
        Xvar ^ weightedSlotPowerSum p (fun _ : Fin N => 1) J * evalWitt K _ ε (monomial J 1) := by
      have h := evalWitt_teichmuller_pow_mul (p := p) (K := K) Xvar (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [hx0, ← map_evalWitt, hW0, ← map_evalWitt, hηmono, hε, evalWitt_wittVariables_monomial,
      hι₂C, hXvar, ← C_pow, ← mul_assoc, ← C_mul, C_mul_monomial, mul_one]
  have hcoeff : (evalWitt K (fun _ : Fin N => m + 1) (x0 + η) P).coeff I =
      evalWitt K _ (evalXShift (p := p) (K := K) m N j)
          (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K I P)) *
        Polynomial.X ^ weightedSlotPowerSum p (fun _ : Fin N => 1) I := by
    rw [evalWitt_add x0 η P (Finset.subset_insert I _), coeff_sum]
    simp only [hterm, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, hGmul⟩ := Ideal.mem_span_singleton.1 (hG ▸ hWmem)
  have hdiv : evalWitt K _ (evalXShift (p := p) (K := K) m N j)
      (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K I P)) *
      Polynomial.X ^ weightedSlotPowerSum p (fun _ : Fin N => 1) I =
      Polynomial.X ^ k * G.coeff I := by
    rw [← hcoeff, hGmul, hXvar, ← C_pow, coeff_C_mul]
  rw [weightAtLeast, mem_restrictSupport_iff]
  intro a ha
  have ha' : (evalWitt K _ (wittMatrixFamily p K m N B) (wittDerivative p K I P)).coeff a ≠ 0 :=
    mem_support_iff.1 (Finset.mem_coe.1 ha)
  have hle : k ≤ weightedSlotPowerSum p (Pi.single j 1 : Fin N → ℕ) a +
      weightedSlotPowerSum p (fun _ : Fin N => 1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (weightedSlotPowerSum p (Pi.single j 1 : Fin N → ℕ) a +
        weightedSlotPowerSum p (fun _ : Fin N => 1) I)) hdiv
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      ite_eq_right hlt] at h
    apply ha'
    rw [← coeff_evalXShift (p := p) j, h]
    simp
  have h3 := weightedSlotPowerSum_eq_indexWeight (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := weightedSlotPowerSum_eq_indexWeight (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have hupper : (k : ℝ) ≤ (indexWeight p (indicatorWeight {j}) a + indexWeight p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hle
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ indexWeight p (indicatorWeight {j}) a + indexWeight p 1 I :=
    le_of_mul_le_mul_right (h5.trans hupper) hp
  change δ - c ≤ indexWeight p (indicatorWeight {j}) a
  linarith

end Derivatives

/-! ## Multi-Slot Counting and Auxiliary Polynomial Construction (`P.M89119`, `P.M89810`) -/

section MultiSlotAux

private abbrev SlotCoord (n : ℕ) := Fin n × ℕ

private abbrev ExpVec (n m : ℕ) := Fin n × Fin (m + 1) → ℕ

private def expWt {n m : ℕ} (w : SlotCoord n → ℕ) (a : ExpVec n m) : ℕ :=
  ∑ v : Fin n × Fin (m + 1), a v * w (v.1, v.2.val)

private def upperBoundPoly {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (N : ℕ)
    (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, Finsupp.weight w a ≤ N

private def lowerBoundPoly {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (s : ℕ)
    (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, s ≤ Finsupp.weight w a

private def sumPowerWt (p : ℕ) {n : ℕ} (v : SlotCoord n) : ℕ := p ^ v.2
private def slotPowerWt (p : ℕ) {n : ℕ} (i : Fin n) (v : SlotCoord n) : ℕ :=
  if v.1 = i then p ^ v.2 else 0
private def tailPowerWt (p : ℕ) {n : ℕ} (i : Fin n) (v : SlotCoord n) : ℕ :=
  if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
private def headSlotWt {n : ℕ} (i : Fin n) (v : SlotCoord n) : ℕ :=
  if v = (i, 0) then 1 else 0
private def levelPowerWt (p : ℕ) {n : ℕ} (v : SlotCoord n) : ℕ := (v.2 + 1) * p ^ v.2
private def polePowerWt (p : ℕ) {n : ℕ} (v : SlotCoord n) : ℕ :=
  if v.2 = 0 then 1 else v.2 * p ^ v.2

private def wittCoordVars (p : ℕ) {n : ℕ} (R : Type*) [CommRing R] (i : Fin n) :
    WittVector p (MvPolynomial (SlotCoord n) R) :=
  WittVector.mk p fun j => X (i, j)

private def evSlots {p n : ℕ} (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (z : Fin n → WittVector p S) : MvPolynomial (SlotCoord n) k →ₐ[k] S :=
  aeval fun v => (z v.1).coeff v.2

private def shiftProdVec (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type*} [CommRing S] (e : Fin n → ℕ)
    (i0 : Fin n) (y : SlotCoord n → S) (i : Fin n) : WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * unitVector p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else unitVector p fun j => y (i, j))

private structure AuxSlotProp {p n : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (SlotCoord n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : SlotCoord n | v.2 ≤ m}
  deg : upperBoundPoly (sumPowerWt p) (n * μ₂) P
  up : ∀ b i, upperBoundPoly (slotPowerWt p i) μ₂
    (evSlots k (applyFrame (B' b) (wittCoordVars p k)) P)
  lo : ∀ b e i0 i, lowerBoundPoly (headSlotWt i) μ₁
    (evSlots k (applyFrame (B' b) (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k))) P)
  pole : ∀ b e i0, upperBoundPoly (tailPowerWt p i0) (μ₂ + 2 * T * ∑ i, e i)
    (evSlots k (applyFrame (B' b) (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k))) P)

section CoordEvHelpers
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

private theorem map_evSlots (φ : S →ₐ[k] S') (z : Fin n → WittVector p S)
    (P : MvPolynomial (SlotCoord n) k) :
    φ (evSlots k z P) = evSlots k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (evSlots k z) = evSlots k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [evSlots]
  exact DFunLike.congr_fun this P

private theorem map_wittCoordVars (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (evSlots k z : MvPolynomial (SlotCoord n) k →+* S) (wittCoordVars p k i) = z i := by
  ext j; simp [evSlots, wittCoordVars]

private theorem map_unitVector (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (unitVector p y) = unitVector p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [unitVector, h]

private theorem map_shiftProdVec (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n)
    (y : SlotCoord n → S) (i : Fin n) :
    WittVector.map φ (shiftProdVec p e i0 y i) = shiftProdVec p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [shiftProdVec, h, map_unitVector]

omit [Fact p.Prime] in
private theorem evSlots_wittCoordVars (P : MvPolynomial (SlotCoord n) k) :
    evSlots k (wittCoordVars p k) P = P := by
  have : evSlots k (wittCoordVars p k) = AlgHom.id k (MvPolynomial (SlotCoord n) k) := by
    ext v : 1; simp [evSlots, wittCoordVars]
  rw [this]; rfl

private theorem evSlots_congr_truncate {m : ℕ} {z z' : Fin n → WittVector p S}
    {P : MvPolynomial (SlotCoord n) k} (hP : P ∈ supported k {v : SlotCoord n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    evSlots k z P = evSlots k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (evSlots k z : MvPolynomial (SlotCoord n) k →+* S))
    (f₂ := (evSlots k z' : MvPolynomial (SlotCoord n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [evSlots]
  · intro v hv _
    simpa [evSlots] using truncate_eq_iff.1 (h v.1) v.2 (hP hv)

omit [Fact p.Prime] in
private theorem evSlots_rename {m d : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : WittFamily p (Fin d) S) (Q : WittCoordinatePolynomial K (fun _ : Fin d => m + 1)) :
    evSlots K z (rename (fun v : WittCoordIdx (fun _ : Fin d => m + 1) => v.1) Q) =
      evalWitt K _ z Q := by
  rw [evSlots, aeval_rename]
  rfl

omit [Fact p.Prime] in
private theorem exists_rename_eq_of_le {m d : ℕ} {K : Type} [Field K]
    {P : MvPolynomial (SlotCoord d) K} (hP : P ∈ supported K {v : SlotCoord d | v.2 ≤ m}) :
    ∃ Q : WittCoordinatePolynomial K (fun _ : Fin d => m + 1),
      rename (fun v : WittCoordIdx (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hv => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hv
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

end CoordEvHelpers

section FiltrationHelpers
variable {p : ℕ} [Fact p.Prime] {σ R S : Type*} [CommRing R] [CommRing S]

-- Project 11 · Q.M18194 · lines 318–325 & Q.M97701
omit [Fact p.Prime] in
private theorem filtration_aeval_of_le [Algebra R S] (Φ : Filtration S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (Monomial.Filtration.term Φ hR u g P hg a ha)

omit [Fact p.Prime] in
private theorem evSlots_filtration {n : ℕ} [Algebra R S] (Φ : Filtration S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : SlotCoord n → ℤ) (z : Fin n → WittVector p S)
    (x : ℤ) (P : MvPolynomial (SlotCoord n) R)
    (hz : ∀ v ∈ P.vars, (z v.1).coeff v.2 ∈ Φ.F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    evSlots R z P ∈ Φ.F x :=
  filtration_aeval_of_le Φ hm hR u _ x P hz hP

omit [Fact p.Prime] in
private theorem weightFiltration_neg_iff {u : σ → ℕ} {s : ℕ} {P : MvPolynomial σ R} :
    lowerBoundPoly u s P ↔ P ∈ (weightFiltration R fun v => -(u v : ℤ)).F (-(s : ℤ)) := by
  constructor
  · intro h a ha
    rw [show Finsupp.weight (fun v => -(u v : ℤ)) a = -(Finsupp.weight u a : ℤ) by
      simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]]
    exact Int.neg_le_neg (by exact_mod_cast h a ha)
  · intro h a ha
    have h1 := mem_weightFiltration.1 h a ha
    rw [show Finsupp.weight (fun v => -(u v : ℤ)) a = -(Finsupp.weight u a : ℤ) by
      simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]] at h1
    exact_mod_cast Int.le_of_neg_le_neg h1

end FiltrationHelpers

section WeightPreservation
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

private def supportFiltration (k : Type*) [Field k] (n m : ℕ) : Filtration (MvPolynomial (SlotCoord n) k) where
  F _ := (supported k {v : SlotCoord n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul ha hb := Subalgebra.mul_mem _ ha hb

omit [Fact p.Prime] [CharP k p] in
private theorem unitVector_degreeBound_supp (m : ℕ) (i : Fin n) :
    DegreeBound (supportFiltration k n m) 0 m
      (unitVector p fun j => (X (i, j) : MvPolynomial (SlotCoord n) k)) := by
  intro j hj
  by_cases h : j = 0
  · subst h
    simp only [unitVector, WittVector.coeff_mk, ite_true]
    exact (supportFiltration k n m).one
  · simp only [unitVector, WittVector.coeff_mk, ite_eq_right h]
    exact X_mem_supported.2 hj

omit [CharP k p] in
private theorem shiftProdVec_degreeBound_supp (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    DegreeBound (supportFiltration k n m) 0 m
      (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k) i) := by
  have h1 : DegreeBound (supportFiltration k n m) 0 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (SlotCoord n) k)) :=
    DegreeBound.teichmuller (X_mem_supported.2 (Nat.zero_le m))
  have h2 := DegreeBound.pow (unitVector_degreeBound_supp (p := p) (k := k) m i0) (e i)
  have h3 : DegreeBound (supportFiltration k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (SlotCoord n) k))
       else unitVector p fun j => X (i, j)) := by
    split_ifs
    · exact DegreeBound.one
    · exact unitVector_degreeBound_supp m i
  have := (h1.mul h2).mul h3
  simpa [shiftProdVec] using this

omit [CharP k p] in
private theorem evSlots_supported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (SlotCoord n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : SlotCoord n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (SlotCoord n) k}
    (hP : P ∈ supported k {v : SlotCoord n | v.2 ≤ m}) :
    evSlots k (applyFrame B z) P ∈ supported k {v : SlotCoord n | v.2 ≤ m} := by
  have hz' : ∀ i, DegreeBound (supportFiltration k n m) 0 m (z i) := fun i j hj => hz i j hj
  have hact := fun i => DegreeBound.applyFrame (k := k)
    (fun c => (supported k _).algebraMap_mem c) B hz' i
  refine evSlots_filtration (supportFiltration k n m) (fun _ _ _ => le_rfl)
    (fun c => (supported k _).algebraMap_mem c) (fun _ => 0) _ 0 P ?_ ?_
  · intro v hv
    have hvm : v.2 ≤ m := (mem_supported.1 hP) hv
    exact hact v.1 v.2 hvm
  · intro a _; simp [Finsupp.weight_apply]

omit [Fact p.Prime] [CharP k p] in
private theorem wittCoordVars_supported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (wittCoordVars p k i).coeff j ∈ supported k {v : SlotCoord n | v.2 ≤ m} := by
  intro j hj
  simp only [wittCoordVars, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

omit [CharP k p] in
private theorem shiftProdVec_supported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k) i).coeff j ∈
      supported k {v : SlotCoord n | v.2 ≤ m} := fun j hj =>
  shiftProdVec_degreeBound_supp m e i0 i j hj

omit [Fact p.Prime] [CharP k p] in
private theorem unitVector_levelBound_pole (m : ℕ) (i : Fin n) :
    LevelBound (weightFiltration k fun v : SlotCoord n => (polePowerWt p v : ℤ)) 0 m
      (unitVector p fun j => (X (i, j) : MvPolynomial (SlotCoord n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [unitVector, WittVector.coeff_mk, ite_true]
    simpa using (weightFiltration k fun v : SlotCoord n => (polePowerWt p v : ℤ)).one
  · simp only [unitVector, WittVector.coeff_mk, ite_eq_right h]
    convert variable_mem (R := k) (fun v : SlotCoord n => (polePowerWt p v : ℤ)) (i, j) using 2
    simp [polePowerWt, h]

private theorem shiftProdVec_levelBound_pole (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    LevelBound (weightFiltration k fun v : SlotCoord n => (polePowerWt p v : ℤ)) 1 m
      (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k) i) := by
  have hm := weightFiltration_mono (R := k) fun v : SlotCoord n => (polePowerWt p v : ℤ)
  have h1 : LevelBound (weightFiltration k fun v : SlotCoord n => (polePowerWt p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (SlotCoord n) k)) := by
    refine DegreeBound.toLevelBound hm (DegreeBound.teichmuller ?_)
    convert variable_mem (R := k) (fun v : SlotCoord n => (polePowerWt p v : ℤ)) (i, 0) using 2
    simp [polePowerWt]
  have h2 := LevelBound.pow hm (unitVector_levelBound_pole (p := p) (k := k) m i0) (e i)
  have h3 : LevelBound (weightFiltration k fun v : SlotCoord n => (polePowerWt p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (SlotCoord n) k))
       else unitVector p fun j => X (i, j)) := by
    split_ifs
    · exact DegreeBound.toLevelBound hm DegreeBound.one
    · exact unitVector_levelBound_pole m i
  have := LevelBound.mul hm (LevelBound.mul hm h1 h2) h3
  simpa [shiftProdVec] using this

omit [Fact p.Prime] [CharP k p] in
private theorem unitVector_degreeBound_negHead (m : ℕ) (i i' : Fin n) :
    DegreeBound (weightFiltration k fun v : SlotCoord n => -(headSlotWt i v : ℤ)) 0 m
      (unitVector p fun j => (X (i', j) : MvPolynomial (SlotCoord n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [unitVector, WittVector.coeff_mk, ite_true]
    simpa using (weightFiltration k fun v : SlotCoord n => -(headSlotWt i v : ℤ)).one
  · simp only [unitVector, WittVector.coeff_mk, ite_eq_right h]
    convert variable_mem (R := k) (fun v : SlotCoord n => -(headSlotWt i v : ℤ)) (i', j) using 2
    simp [headSlotWt, h]

omit [CharP k p] in
private theorem shiftProdVec_degreeBound_negHead (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    DegreeBound (weightFiltration k fun v : SlotCoord n => -(headSlotWt i v : ℤ))
      (if i' = i then -1 else 0) m
      (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k) i') := by
  have h1 : DegreeBound (weightFiltration k fun v : SlotCoord n => -(headSlotWt i v : ℤ))
      (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (SlotCoord n) k)) := by
    refine DegreeBound.teichmuller ?_
    convert variable_mem (R := k) (fun v : SlotCoord n => -(headSlotWt i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [headSlotWt, h]
  have h2 := DegreeBound.pow (unitVector_degreeBound_negHead (p := p) (k := k) m i i0) (e i')
  have h3 : DegreeBound (weightFiltration k fun v : SlotCoord n => -(headSlotWt i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (SlotCoord n) k))
       else unitVector p fun j => X (i', j)) := by
    split_ifs
    · exact DegreeBound.one
    · exact unitVector_degreeBound_negHead m i i'
  have := (h1.mul h2).mul h3
  simpa [shiftProdVec] using this

private theorem evSlots_applyFrame_levelWeight (Φ : Filtration (MvPolynomial (SlotCoord n) k))
    (hm : Monotone Φ.F) (hk : ∀ c : k, algebraMap k (MvPolynomial (SlotCoord n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p (MvPolynomial (SlotCoord n) k)) (hz : ∀ i m, LevelBound Φ 1 m (z i))
    {s : ℕ} {P : MvPolynomial (SlotCoord n) k} (hP : upperBoundPoly (levelPowerWt p) s P) :
    evSlots k (applyFrame B z) P ∈ Φ.F s := by
  refine evSlots_filtration Φ hm hk (fun v => (levelPowerWt p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := LevelBound.applyFrame hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [levelPowerWt]; push_cast; ring
  · intro a ha
    rw [weight_cast]
    exact_mod_cast hP a ha

private theorem upperBound_ev_wittCoordVars (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {P : MvPolynomial (SlotCoord n) k} {s : ℕ} (hP : upperBoundPoly (levelPowerWt p) s P) :
    upperBoundPoly (levelPowerWt p) s (evSlots k (applyFrame B (wittCoordVars p k)) P) := by
  have hz : ∀ i m, LevelBound (weightFiltration k fun v : SlotCoord n => (levelPowerWt p v : ℤ))
      1 m (wittCoordVars p k i) := by
    intro i m j _
    simp only [wittCoordVars, WittVector.coeff_mk]
    convert variable_mem (R := k) (fun v : SlotCoord n => (levelPowerWt p v : ℤ)) (i, j) using 2
    simp only [levelPowerWt]; push_cast; ring
  have hmem := evSlots_applyFrame_levelWeight _
    (weightFiltration_mono fun v : SlotCoord n => (levelPowerWt p v : ℤ))
    (fun c => by rw [algebraMap_eq]; exact constant_mem _ c) B _ hz hP
  intro a ha
  have := mem_weightFiltration.1 hmem a ha
  rw [weight_cast] at this
  exact_mod_cast this

private theorem upperBound_ev_shiftProdVec (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (e : Fin n → ℕ) (i0 : Fin n) {P : MvPolynomial (SlotCoord n) k} {s : ℕ}
    (hP : upperBoundPoly (levelPowerWt p) s P) :
    upperBoundPoly (polePowerWt p) s
      (evSlots k (applyFrame B (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k))) P) := by
  have hmem := evSlots_applyFrame_levelWeight
    (weightFiltration k fun v : SlotCoord n => (polePowerWt p v : ℤ))
    (weightFiltration_mono fun v : SlotCoord n => (polePowerWt p v : ℤ))
    (fun c => by rw [algebraMap_eq]; exact constant_mem _ c) B _
    (fun i m => shiftProdVec_levelBound_pole m e i0 i) hP
  intro a ha
  have := mem_weightFiltration.1 hmem a ha
  rw [weight_cast] at this
  exact_mod_cast this

omit [CharP k p] in
private theorem lowerBound_shiftProdVec_of_slotPowerWt (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (e : Fin n → ℕ) (i0 i : Fin n) {P : MvPolynomial (SlotCoord n) k} {μ : ℕ}
    (hP : lowerBoundPoly (slotPowerWt p i) μ (evSlots k (applyFrame B (wittCoordVars p k)) P)) :
    lowerBoundPoly (headSlotWt i) μ
      (evSlots k (applyFrame B (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k))) P) := by
  set z := shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k)
  have heq : evSlots k (applyFrame B z) P =
      evSlots k z (evSlots k (applyFrame B (wittCoordVars p k)) P) := by
    rw [map_evSlots]
    simp_rw [map_applyFrame (evSlots k z) B (wittCoordVars p k), map_wittCoordVars]
  rw [heq, weightFiltration_neg_iff]
  refine evSlots_filtration (weightFiltration k fun v : SlotCoord n => -(headSlotWt i v : ℤ))
    (weightFiltration_mono _) (fun c => by rw [algebraMap_eq]; exact constant_mem _ c)
    (fun v => -(slotPowerWt p i v : ℤ)) _ (-μ) _ ?_ (weightFiltration_neg_iff.1 hP)
  intro v _
  have := shiftProdVec_degreeBound_negHead (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [slotPowerWt, h]

end WeightPreservation

section SeriesEstimates

private noncomputable def seriesWt {n m : ℕ} (x : ℝ≥0∞) (w : SlotCoord n → ℕ)
    (A : ExpVec n m → Prop) : ℝ≥0∞ :=
  by classical exact ∑' a : ExpVec n m, if A a then x ^ expWt w a else 0

private theorem tsum_expVec_eq_prod {n m : ℕ} (x : ℝ≥0∞) (w : SlotCoord n → ℕ) :
    seriesWt (n := n) (m := m) x w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ := by
  classical
  set e := Fintype.equivFin (Fin n × Fin (m + 1))
  have h1 := tsum_weight_eq_prod (n := Fintype.card (Fin n × Fin (m + 1))) x
    (fun j => w ((e.symm j).1, (e.symm j).2.val))
  have h2 : ∏ j, (1 - x ^ w ((e.symm j).1, (e.symm j).2.val))⁻¹ =
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ :=
    (Fintype.prod_equiv e _ _ (fun v => by simp)).symm
  rw [h2] at h1
  rw [← h1, ← (Equiv.arrowCongr e (Equiv.refl ℕ)).tsum_eq]
  simp only [seriesWt, ite_true, expWt]
  refine tsum_congr fun a => ?_
  have hs : ∑ j, w ((e.symm j).1, (e.symm j).2.val) * a (e.symm j) =
      ∑ v : Fin n × Fin (m + 1), a v * w (v.1, v.2.val) := by
    rw [← Fintype.sum_equiv e (fun v => w (v.1, v.2.val) * a v)
      (fun j => w ((e.symm j).1, (e.symm j).2.val) * a (e.symm j)) (fun v => by simp)]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have heq : ∀ j, (Equiv.arrowCongr e (Equiv.refl ℕ) a) j = a (e.symm j) := fun _ => rfl
  simp_rw [heq, hs]

private theorem expWt_add {n m : ℕ} (w : SlotCoord n → ℕ) (a b : ExpVec n m) :
    expWt w (a + b) = expWt w a + expWt w b := by
  unfold expWt; simp [add_mul, Finset.sum_add_distrib]

-- Project 11 · Q.M15210 · lines 56–65 & 123–134
private theorem last_mul_one_sub_pow (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α β : ℕ) :
    (β : ℝ) * t ^ β * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have ha : ∑ i ∈ Finset.range α, t ^ i ≤ α := by
    have := Finset.sum_le_card_nsmul (Finset.range α) (fun i => t ^ i) 1
      fun i _ => pow_le_one₀ h0 h1
    simpa [nsmul_eq_mul] using this
  have hb := last_power_le_geometric_sum t h0 h1 β
  have h2 : 0 ≤ 1 - t := by linarith
  have h3 : 0 ≤ (β : ℝ) * t ^ β := by positivity
  have h4 : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg h3 h2),
    mul_le_mul_of_nonneg_left hb (mul_nonneg h4 h2)]

private theorem scaled_pow_inv_one_sub_le {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ}
    (hα : 0 < α) (hβ : 0 < β) :
    (β : ℝ≥0∞) * x ^ β * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have hxNonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hxReal := toReal_lt_one hx
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  have hxpow : x ^ β = ENNReal.ofReal (x.toReal ^ β) := by
    rw [ENNReal.ofReal_pow hxNonneg, ENNReal.ofReal_toReal hxt]
  rw [inv_one_sub_pow_eq_ofReal hx hβ, inv_one_sub_pow_eq_ofReal hx hα, hxpow,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (α : ℕ),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := by have := pow_lt_one₀ hxNonneg hxReal hβ.ne'; linarith
  have ha : 0 < 1 - x.toReal ^ α := by have := pow_lt_one₀ hxNonneg hxReal hα.ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact last_mul_one_sub_pow _ hxNonneg hxReal.le α β

-- Project 11 · Q.M56457 · lines 12–110
private theorem prod_even_sq_le (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), (2 * j + 2)) ^ 2 ≤
      4 * (m + 1) * (∏ j ∈ Finset.range (m + 1), (2 * j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ (fun j => 2 * j + 1), mul_pow, mul_pow]
    have key : 4 * (m + 1) * (2 * (m + 1) + 2) ^ 2 ≤ 4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2 := by
      ring_nf; nlinarith
    calc (∏ j ∈ Finset.range (m + 1), (2 * j + 2)) ^ 2 * (2 * (m + 1) + 2) ^ 2
        ≤ 4 * (m + 1) * (∏ j ∈ Finset.range (m + 1), (2 * j + 1)) ^ 2 * (2 * (m + 1) + 2) ^ 2 :=
          Nat.mul_le_mul_right _ ih
      _ = (4 * (m + 1) * (2 * (m + 1) + 2) ^ 2) * (∏ j ∈ Finset.range (m + 1), (2 * j + 1)) ^ 2 := by ring
      _ ≤ (4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2) * (∏ j ∈ Finset.range (m + 1), (2 * j + 1)) ^ 2 :=
          Nat.mul_le_mul_right _ key
      _ = _ := by ring

private theorem prod_even_le_pow {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ Finset.range (m + 1), (2 * j + 2) ≤
      2 * 2 ^ h * ∏ j ∈ Finset.range (m + 1), (2 * j + 1) := by
  rw [← Nat.pow_le_pow_iff_left two_ne_zero]
  calc _ ≤ 4 * (m + 1) * (∏ j ∈ Finset.range (m + 1), (2 * j + 1)) ^ 2 := prod_even_sq_le m
    _ ≤ 4 * 4 ^ h * (∏ j ∈ Finset.range (m + 1), (2 * j + 1)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm h 2, pow_mul]; norm_num

private theorem prod_even_range_le {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ Finset.range m, (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ Finset.range m, (2 * j + 1) := by
  rcases m with _ | m
  · have := Nat.one_le_two_pow (n := h); simp; omega
  · exact prod_even_le_pow (by omega)

private theorem prod_add_four_eq (m : ℕ) :
    ∏ j ∈ Finset.range m, (2 * j + 4) = (m + 1) * ∏ j ∈ Finset.range m, (2 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]; ring

private theorem prod_le_of_mul_le {ι : Type*} (s : Finset ι) (A B : ι → ℕ) (c : ℕ)
    (hB : ∀ j ∈ s, 0 < B j) (F F' : ι → ℝ≥0∞)
    (h : ∀ j ∈ s, (B j : ℝ≥0∞) * F' j ≤ A j * F j)
    (hc : ∏ j ∈ s, A j ≤ c * ∏ j ∈ s, B j) :
    ∏ j ∈ s, F' j ≤ c * ∏ j ∈ s, F j := by
  have h1 : (∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F' j ≤
      (∏ j ∈ s, (B j : ℝ≥0∞)) * (c * ∏ j ∈ s, F j) := by
    rw [← Finset.prod_mul_distrib]
    calc _ ≤ ∏ j ∈ s, ((A j : ℝ≥0∞) * F j) := Finset.prod_le_prod h
      _ = (∏ j ∈ s, (A j : ℝ≥0∞)) * ∏ j ∈ s, F j := Finset.prod_mul_distrib
      _ ≤ (c * ∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F j := by gcongr; exact_mod_cast hc
      _ = _ := by ring
  have hBne0 : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j hj; exact_mod_cast (hB j hj).ne'
  have hnt : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun j _ => ENNReal.natCast_ne_top _
  exact (ENNReal.mul_le_mul_iff_right hBne0 hnt).1 h1

private theorem lt_one_of_pow_eq_inv_two {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) : z < 1 := by
  by_contra hc; push Not at hc
  have : 1 ≤ z ^ (2 * T) := one_le_pow₀ hc
  rw [hz] at this
  exact absurd this (by norm_num)

private theorem scaled_inv_one_sub_mul_le {x : ℝ≥0∞} (hx : x < 1) {c d e : ℕ}
    (he : 0 < e) (hc : 0 < c) (hcd : c ≤ d) :
    (c : ℝ≥0∞) * (1 - x ^ (c * e))⁻¹ ≤ d * (1 - x ^ (d * e))⁻¹ := by
  have := scaled_inv_one_sub_pow_mono hx (α := d * e) (β := c * e) (Nat.mul_pos hc he)
    (Nat.mul_le_mul_right _ hcd)
  push_cast at this
  have he0 : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.ne'
  rw [mul_comm (c : ℝ≥0∞) e, mul_comm (d : ℝ≥0∞) e, mul_assoc, mul_assoc] at this
  exact (ENNReal.mul_le_mul_iff_right he0 (ENNReal.natCast_ne_top _)).1 this

private theorem seriesWt_tail_shift_le {n m : ℕ} {x c : ℝ≥0∞} (hx : x ≤ 1)
    (w D : SlotCoord n → ℕ) (K : ℕ) (A : ExpVec n m → Prop)
    (hD : ∀ v, D v ≤ 2 * w v) (hA : ∀ a, A a → K ≤ expWt D a) (hc : c * x ^ K ≤ 1) :
    c * seriesWt (x ^ 2) w A ≤
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
  classical
  rw [← tsum_expVec_eq_prod x (fun v => 2 * w v - D v)]
  unfold seriesWt
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  have hsum : expWt (fun v => 2 * w v - D v) a + expWt D a = 2 * expWt w a := by
    unfold expWt; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_add, Nat.sub_add_cancel (hD _)]; ring
  by_cases h1 : A a
  · rw [ite_eq_left h1, ite_eq_left trivial]
    calc c * (x ^ 2) ^ expWt w a = x ^ expWt (fun v => 2 * w v - D v) a * (c * x ^ expWt D a) := by
          rw [← pow_mul, ← hsum, pow_add]; ring
      _ ≤ x ^ expWt (fun v => 2 * w v - D v) a * (c * x ^ K) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hx (hA a h1)))
      _ ≤ x ^ expWt (fun v => 2 * w v - D v) a * 1 := mul_le_mul' le_rfl hc
      _ = _ := mul_one _
  · rw [ite_eq_right h1]; simp

private theorem two_pow_mul_inv_two_pow {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) (u : ℕ) :
    (2 : ℝ≥0∞) ^ u * z ^ (2 * u * T) = 1 := by
  rw [show 2 * u * T = 2 * T * u by ring, pow_mul, hz, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

private theorem seriesWt_sq_univ {n m : ℕ} (z : ℝ≥0∞) (w : SlotCoord n → ℕ) :
    seriesWt (n := n) (m := m) (z ^ 2) w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - z ^ (2 * w (v.1, v.2.val)))⁻¹ := by
  rw [tsum_expVec_eq_prod]; simp only [← pow_mul]

-- Project 11 · Q.M15210 · lines 136–245
private theorem low_slot_series_bound {n m p T l : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x ^ T = 2⁻¹)
    (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (i : Fin n) :
    ((m + 2 : ℕ) : ℝ≥0∞) * seriesWt (m := m) x (levelPowerWt p) (fun a => expWt (slotPowerWt p i) a < l * T) ≤
      2 * 2 ^ l * seriesWt (n := n) (m := m) x (levelPowerWt p) (fun _ => True) := by
  classical
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    have h1 := one_le_pow₀ (n := T) h
    rw [hx] at h1
    exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)))
  have hshift : seriesWt (m := m) x (levelPowerWt p) (fun a => expWt (slotPowerWt p i) a < l * T) ≤
      2 ^ l * seriesWt (m := m) x (fun v => levelPowerWt p v + slotPowerWt p i v) (fun _ => True) := by
    simp only [seriesWt, ite_true]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs with h
    · have hwt : expWt (fun v => levelPowerWt p v + slotPowerWt p i v) a =
          expWt (levelPowerWt p) a + expWt (slotPowerWt p i) a := by
        simp only [expWt, mul_add, Finset.sum_add_distrib]
      have hxpow : (1 : ℝ≥0∞) ≤ x ^ expWt (slotPowerWt p i) a * 2 ^ l := by
        calc (1 : ℝ≥0∞) = x ^ (l * T) * 2 ^ l := by
              rw [mul_comm l T, pow_mul, hx, ← ENNReal.inv_pow,
                ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
                  (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
          _ ≤ x ^ expWt (slotPowerWt p i) a * 2 ^ l :=
              mul_le_mul_left (pow_le_pow_of_le_one zero_le hx1.le h.le) _
      calc x ^ expWt (levelPowerWt p) a = x ^ expWt (levelPowerWt p) a * 1 := (mul_one _).symm
        _ ≤ x ^ expWt (levelPowerWt p) a * (x ^ expWt (slotPowerWt p i) a * 2 ^ l) := by gcongr
        _ = 2 ^ l * x ^ expWt (fun v => levelPowerWt p v + slotPowerWt p i v) a := by
          rw [hwt, pow_add]; ring
    · exact zero_le
  have hf : ∀ v : Fin n × Fin (m + 1),
      ((if v.1 = i then v.2.val + 2 else 1 : ℕ) : ℝ≥0∞) *
        x ^ (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) *
        (1 - x ^ (levelPowerWt p (v.1, v.2.val) + slotPowerWt p i (v.1, v.2.val)))⁻¹ ≤
      ((if v.1 = i then v.2.val + 1 else 1 : ℕ) : ℝ≥0∞) * (1 - x ^ levelPowerWt p (v.1, v.2.val))⁻¹ := by
    rintro ⟨i', j⟩
    by_cases hi : i' = i
    · subst hi
      simp only [levelPowerWt, slotPowerWt, ite_true]
      have hpj : 0 < p ^ (j : ℕ) := pow_pos hp _
      have hg := scaled_pow_inv_one_sub_le hx1 (α := (j + 1) * p ^ (j : ℕ)) (β := (j + 2) * p ^ (j : ℕ))
        (by positivity) (by positivity)
      have heq : (j.val + 1) * p ^ j.val + p ^ j.val = (j.val + 2) * p ^ j.val := by ring
      rw [heq]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptop : (p : ℝ≥0∞) ^ (j : ℕ) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptop]
      convert hg using 1 <;> ring
    · simp [hi, slotPowerWt]
  have hprod := Finset.prod_le_prod fun v (_ : v ∈ Finset.univ) => hf v
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Nat.cast_prod] at hprod
  have hC : ∀ c : ℕ, ∏ v : Fin n × Fin (m + 1), (if v.1 = i then v.2.val + c else 1) =
      ∏ k ∈ Finset.range (m + 1), (k + c) := by
    intro c
    rw [Fintype.prod_prod_type]
    have : ∀ i' : Fin n, ∏ j : Fin (m + 1), (if i' = i then j.val + c else 1) =
        if i' = i then ∏ j : Fin (m + 1), (j.val + c) else 1 := by
      intro i'; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun i' _ => this i'), Finset.prod_ite_eq' Finset.univ i]
    simp [Fin.prod_univ_eq_prod_range (fun k => k + c)]
  have hfac2 : ∀ N : ℕ, ∏ k ∈ Finset.range N, (k + 2) = (N + 1).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (N + 1)]; ring
  rw [hC 2, hC 1, hfac2 (m + 1), Finset.prod_range_add_one_eq_factorial] at hprod
  have hE : ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) ≤ T := by
    rw [Fintype.sum_prod_type]
    have : ∀ i' : Fin n, ∑ j : Fin (m + 1), (if i' = i then (j.val + 2) * p ^ j.val else 0) =
        if i' = i then ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val else 0 := by
      intro i'; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun i' _ => this i'), Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ite_true]
    calc ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val ≤ ∑ _j : Fin (m + 1), (m + 2) * p ^ m :=
          Finset.sum_le_sum fun j _ => by
            have := j.isLt
            exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))
      _ = (m + 1) * (m + 2) * p ^ m := by simp [Finset.sum_const]; ring
      _ ≤ T := hT
  have hxE : 2⁻¹ ≤ x ^ ∑ v : Fin n × Fin (m + 1),
      (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) :=
    hx ▸ pow_le_pow_of_le_one zero_le hx1.le hE
  have hfac : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  have hF0 : ((m + 1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hFtop : ((m + 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set PA := ∏ v : Fin n × Fin (m + 1),
    (1 - x ^ (levelPowerWt p (v.1, v.2.val) + slotPowerWt p i (v.1, v.2.val)))⁻¹
  set PB := ∏ v : Fin n × Fin (m + 1), (1 - x ^ levelPowerWt p (v.1, v.2.val))⁻¹
  set xE := x ^ ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0)
  have h3 : xE * (((m + 2 : ℕ) : ℝ≥0∞) * PA) ≤ PB := by
    rw [← ENNReal.mul_le_mul_iff_right hF0 hFtop]
    calc ((m + 1).factorial : ℝ≥0∞) * (xE * (((m + 2 : ℕ) : ℝ≥0∞) * PA)) =
        (((m + 2).factorial : ℕ) : ℝ≥0∞) * xE * PA := by rw [hfac]; push_cast; ring
      _ ≤ _ := hprod
  have key : ((m + 2 : ℕ) : ℝ≥0∞) * PA ≤ 2 * PB := by
    calc ((m + 2 : ℕ) : ℝ≥0∞) * PA = 2 * (2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * PA)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * PB := by
          gcongr
          calc 2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * PA) ≤ xE * (((m + 2 : ℕ) : ℝ≥0∞) * PA) := by gcongr
            _ ≤ PB := h3
  calc ((m + 2 : ℕ) : ℝ≥0∞) * seriesWt (m := m) x (levelPowerWt p) (fun a => expWt (slotPowerWt p i) a < l * T)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) * (2 ^ l * seriesWt (m := m) x
          (fun v => levelPowerWt p v + slotPowerWt p i v) (fun _ => True)) := by gcongr
    _ = 2 ^ l * (((m + 2 : ℕ) : ℝ≥0∞) * PA) := by rw [tsum_expVec_eq_prod]; ring
    _ ≤ 2 ^ l * (2 * PB) := by gcongr
    _ = 2 * 2 ^ l * seriesWt (n := n) (m := m) x (levelPowerWt p) (fun _ => True) := by
        rw [tsum_expVec_eq_prod]; ring

-- Project 11 · Q.M56457 · lines 114–262
private theorem high_slot_series_bound {n m p T u h : ℕ} (hp : 0 < p) {z : ℝ≥0∞}
    (hz : z ^ (2 * T) = 2⁻¹) (hh : m + 1 ≤ 4 ^ h) (i : Fin n) :
    2 ^ u * seriesWt (m := m) (z ^ 2) (levelPowerWt p) (fun a => 2 * u * T < expWt (slotPowerWt p i) a) ≤
      2 * 2 ^ h * seriesWt (n := n) (m := m) (z ^ 2) (levelPowerWt p) (fun _ => True) := by
  have hzlt : z < 1 := lt_one_of_pow_eq_inv_two hz
  have hD : ∀ v : SlotCoord n, slotPowerWt p i v ≤ 2 * levelPowerWt p v := by
    intro v; unfold slotPowerWt levelPowerWt; split_ifs
    · have : p ^ v.2 ≤ (v.2 + 1) * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
  refine (seriesWt_tail_shift_le hzlt.le (levelPowerWt p) (slotPowerWt p i) (2 * u * T) _ hD
    (fun a ha => ha.le) (two_pow_mul_inv_two_pow hz u).le).trans ?_
  rw [seriesWt_sq_univ]
  have key := prod_le_of_mul_le (Finset.univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if v.1 = i then 2 * v.2.val + 2 else 1)
    (fun v => if v.1 = i then 2 * v.2.val + 1 else 1)
    (2 * 2 ^ h) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * levelPowerWt p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * levelPowerWt p (v.1, v.2.val) - slotPowerWt p i (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key; exact key
  · intro v _
    by_cases hv : v.1 = i
    · simp only [hv, ite_true, slotPowerWt, levelPowerWt]
      have e1 : 2 * ((v.2.val + 1) * p ^ v.2.val) - p ^ v.2.val = (2 * v.2.val + 1) * p ^ v.2.val := by
        apply Nat.sub_eq_of_eq_add; ring
      have e2 : 2 * ((v.2.val + 1) * p ^ v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by ring
      rw [e1, e2]
      have := scaled_inv_one_sub_mul_le hzlt (c := 2 * v.2.val + 1) (d := 2 * v.2.val + 2)
        (e := p ^ v.2.val) (pow_pos hp _) (by omega) (by omega)
      push_cast at this ⊢; exact this
    · simp [hv, slotPowerWt]
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    rw [Fin.prod_univ_eq_prod_range (fun j => 2 * j + 2),
      Fin.prod_univ_eq_prod_range (fun j => 2 * j + 1)]
    exact prod_even_le_pow hh

private theorem pole_series_bound {n m p T u h l : ℕ} (hp : 0 < p) {z : ℝ≥0∞}
    (hz : z ^ (2 * T) = 2⁻¹) (hh : m + 1 ≤ 4 ^ h) (i0 : Fin n) :
    2 ^ u * 2 ^ (l * n) * seriesWt (m := m) (z ^ 2) (polePowerWt p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < expWt (tailPowerWt p i0) a) ≤
      2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n *
        seriesWt (n := n) (m := m) (z ^ 2) (levelPowerWt p) (fun _ => True) := by
  have hzlt : z < 1 := lt_one_of_pow_eq_inv_two hz
  set s : ExpVec n m := fun v => if (v.2 : ℕ) = 0 then l * T else 0 with hs
  have hws : expWt (polePowerWt p) s = n * (l * T) := by
    unfold expWt; rw [Fintype.sum_prod_type]; simp [hs, Fin.sum_univ_succ, polePowerWt]
  have hwy : expWt (tailPowerWt p i0) s = 0 := by
    unfold expWt; refine Finset.sum_eq_zero fun v _ => ?_
    simp only [hs, tailPowerWt]; split_ifs <;> simp_all
  have hshift : 2 ^ (l * n) * seriesWt (m := m) (z ^ 2) (polePowerWt p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < expWt (tailPowerWt p i0) a) ≤
      seriesWt (m := m) (z ^ 2) (polePowerWt p) (fun a => 2 * u * T < expWt (tailPowerWt p i0) a) := by
    unfold seriesWt
    rw [← ENNReal.tsum_mul_left, ← (add_left_injective s).tsum_eq]
    · refine ENNReal.tsum_le_tsum fun b => ?_
      by_cases hb : (∀ i, l * T ≤ (b + s) (i, 0)) ∧ 2 * u * T < expWt (tailPowerWt p i0) (b + s)
      · rw [ite_eq_left hb]
        rw [expWt_add, hwy, add_zero] at hb
        rw [ite_eq_left hb.2, expWt_add, hws, pow_add]
        have e : (z ^ 2) ^ (n * (l * T)) = z ^ (2 * (l * n) * T) := by
          rw [← pow_mul]; congr 1; ring
        rw [e, mul_left_comm, two_pow_mul_inv_two_pow hz, mul_one]
      · rw [ite_eq_right hb]; simp
    · intro a ha
      have hP : (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < expWt (tailPowerWt p i0) a := by
        by_contra hc; exact ha (by simp only; rw [ite_eq_right hc, mul_zero])
      refine ⟨a - s, ?_⟩
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, hs]
      split_ifs with hv
      · have : v = (v.1, 0) := Prod.ext rfl (Fin.ext hv)
        have h2 := hP.1 v.1
        rw [← this] at h2
        omega
      · simp
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hshift).trans ?_
  have hD : ∀ v : SlotCoord n, tailPowerWt p i0 v ≤ 2 * polePowerWt p v := by
    intro v; unfold tailPowerWt polePowerWt; split_ifs with h1 h2
    · exact absurd h2 h1.2
    · have : p ^ v.2 ≤ v.2 * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine (seriesWt_tail_shift_le hzlt.le (polePowerWt p) (tailPowerWt p i0) (2 * u * T) _ hD
    (fun a ha => ha.le) (two_pow_mul_inv_two_pow hz u).le).trans ?_
  rw [seriesWt_sq_univ]
  have hc : ∏ v : Fin n × Fin (m + 1), (if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2) ≤
      2 * 2 ^ h * (m + 1) ^ n * ∏ v : Fin n × Fin (m + 1),
        (if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    have hrow : ∀ i : Fin n, ∏ j : Fin (m + 1), (if (j : ℕ) = 0 then 1 else 2 * (j : ℕ) + 2) ≤
        ((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ)) := by
      intro i
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ite_true, one_mul, Fin.val_succ, Nat.add_one_ne_zero, ite_false]
      have hA : ∏ k : Fin m, (2 * ((k : ℕ) + 1) + 2) = ∏ k ∈ Finset.range m, (2 * k + 4) := by
        rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun k _ => by ring
      rw [hA, prod_add_four_eq]
      split_ifs with hi
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1) - 1) = ∏ k ∈ Finset.range m, (2 * k + 1) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun k _ => by omega
        rw [hB]
        calc (m + 1) * ∏ k ∈ Finset.range m, (2 * k + 2)
            ≤ (m + 1) * (2 * 2 ^ h * ∏ k ∈ Finset.range m, (2 * k + 1)) :=
              Nat.mul_le_mul_left _ (prod_even_range_le hh)
          _ = _ := by ring
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1)) = ∏ k ∈ Finset.range m, (2 * k + 2) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun k _ => by ring
        rw [hB, mul_one]
    calc _ ≤ ∏ i : Fin n, (((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ))) :=
          Finset.prod_le_prod fun i _ => hrow i
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Finset.prod_ite_eq' Finset.univ i0]
          simp only [Finset.mem_univ, ite_true]; ring
  have key := prod_le_of_mul_le (Finset.univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2)
    (fun v => if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ))
    (2 * 2 ^ h * (m + 1) ^ n) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * levelPowerWt p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * polePowerWt p (v.1, v.2.val) - tailPowerWt p i0 (v.1, v.2.val)))⁻¹)
    ?_ hc
  · push_cast at key ⊢; exact key
  · intro v _
    have htwo : 2 * levelPowerWt p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by
      unfold levelPowerWt; ring
    by_cases hj : (v.2 : ℕ) = 0
    · have hw1 : 2 * polePowerWt p (v.1, v.2.val) - tailPowerWt p i0 (v.1, v.2.val) = 2 := by
        unfold polePowerWt tailPowerWt; rw [ite_eq_left hj, ite_eq_right (fun h => h.2 hj)]
      rw [ite_eq_left hj, ite_eq_left hj, hw1, htwo, hj]; simp
    · rw [ite_eq_right hj, ite_eq_right hj, htwo]
      have hq : 0 < p ^ v.2.val := pow_pos hp _
      by_cases hv : v.1 = i0
      · have hw1 : 2 * polePowerWt p (v.1, v.2.val) - tailPowerWt p i0 (v.1, v.2.val) =
            (2 * v.2.val - 1) * p ^ v.2.val := by
          unfold polePowerWt tailPowerWt
          rw [ite_eq_right hj, ite_eq_left ⟨hv, hj⟩, Nat.sub_mul, one_mul, mul_assoc]
        rw [ite_eq_left hv, hw1]
        have := scaled_inv_one_sub_mul_le hzlt (c := 2 * v.2.val - 1) (d := 2 * v.2.val + 2)
          (e := p ^ v.2.val) hq (by omega) (by omega)
        push_cast at this ⊢; exact this
      · have hw1 : 2 * polePowerWt p (v.1, v.2.val) - tailPowerWt p i0 (v.1, v.2.val) =
            (2 * v.2.val) * p ^ v.2.val := by
          unfold polePowerWt tailPowerWt
          rw [ite_eq_right hj, ite_eq_right (fun h => hv h.1), Nat.sub_zero]; ring
        rw [ite_eq_right hv, hw1]
        have := scaled_inv_one_sub_mul_le hzlt (c := 2 * v.2.val) (d := 2 * v.2.val + 2)
          (e := p ^ v.2.val) hq (by omega) (by omega)
        push_cast at this ⊢; exact this

-- Project 11 · P.M89119 · lines 10–194 & Q.M57844 · lines 13–42
private def MultiSlotMarginProp (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, seriesWt (m := m) x (levelPowerWt p)
        (fun a => expWt (slotPowerWt p i) a < l * T)
      + ∑ i : Fin n, seriesWt (m := m) x (levelPowerWt p)
          (fun a => (l + c) * T < expWt (slotPowerWt p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, seriesWt (m := m) x (polePowerWt p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + c) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a))
    < seriesWt (n := n) (m := m) x (levelPowerWt p) (fun _ => True)

private theorem seriesWt_mono {n m : ℕ} (x : ℝ≥0∞) (w : SlotCoord n → ℕ) {A B : ExpVec n m → Prop}
    (h : ∀ a, A a → B a) : seriesWt x w A ≤ seriesWt x w B := by
  classical
  unfold seriesWt
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : A a
  · simp [ha, h a ha]
  · simp [ha]

private theorem cancel_two_pow {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h

private theorem seriesWt_univ_ne {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    seriesWt (n := n) (m := m) x (levelPowerWt p) (fun _ => True) ≠ 0 ∧
    seriesWt (n := n) (m := m) x (levelPowerWt p) (fun _ => True) ≠ ⊤ := by
  rw [tsum_expVec_eq_prod]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : levelPowerWt p (v.1, v.2.val) ≠ 0 := by
    simp only [levelPowerWt]; exact mul_ne_zero (by omega) (pow_ne_zero _ hp.ne')
  exact (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx hw)).ne'

private theorem tsum_inv_two_sum (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [tsum_prod_coordinates n fun _ k => (2⁻¹ : ℝ≥0∞) ^ k]
  simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]

-- Project 11 · P.M89119 · lines 21–192
private theorem multiSlotMargin (n q b c' l : ℕ) (hb : 8 * q * n ≤ 2 ^ b)
    (hc' : 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c') :
    MultiSlotMarginProp n q (b + 1 + 2 * c') (4 ^ ((l + b + 1) / 2) - 1) l := by
  unfold MultiSlotMarginProp
  intro p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4pow : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hTpos : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with hzdef
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [hzdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0 : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hzlt : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hzlt two_ne_zero
  have hzsq : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtop⟩ := seriesWt_univ_ne (n := n) (m := m) hp hx1
  set F := seriesWt (n := n) (m := m) (z ^ 2) (levelPowerWt p) (fun _ => True) with hFdef
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
      (fun a => expWt (slotPowerWt p i) a < l * T) ≤ 2 * F := by
    intro i
    have hl := low_slot_series_bound (l := l) hp hzsq hT i
    apply cancel_two_pow l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4pow]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => expWt (slotPowerWt p i) a < l * T))
        = 2 ^ (l + b) * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
            (fun a => expWt (slotPowerWt p i) a < l * T) := by rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
            (fun a => expWt (slotPowerWt p i) a < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
      (fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a) ≤ 2 * F := by
    intro i
    have hu := high_slot_series_bound (u := h + c') hp hz h4.le i
    apply cancel_two_pow h
    have hmono := seriesWt_mono (m := m) (z ^ 2) (levelPowerWt p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a)
      (B := fun a => 2 * (h + c') * T < expWt (slotPowerWt p i) a) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a))
        = 2 ^ (h + c') * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => 2 * (h + c') * T < expWt (slotPowerWt p i) a) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4pow, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have hpole : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * seriesWt (m := m) (z ^ 2) (polePowerWt p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a)
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := pole_series_bound (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := seriesWt_mono (m := m) (z ^ 2) (polePowerWt p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < expWt (tailPowerWt p i0) a)
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < expWt (tailPowerWt p i0) a)
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := seriesWt (m := m) (z ^ 2) (polePowerWt p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < expWt (tailPowerWt p i0) a) with hS
    have hEbound : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply cancel_two_pow (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * seriesWt (m := m) (z ^ 2) (polePowerWt p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < expWt (tailPowerWt p i0) a) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, seriesWt (m := m) (z ^ 2) (levelPowerWt p)
      (fun a => expWt (slotPowerWt p i) a < l * T)) ≤ F := by
    apply cancel_two_pow b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => expWt (slotPowerWt p i) a < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => expWt (slotPowerWt p i) a < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, seriesWt (m := m) (z ^ 2) (levelPowerWt p)
      (fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a)) ≤ F := by
    apply cancel_two_pow c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a)))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3 : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, seriesWt (m := m) (z ^ 2) (polePowerWt p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a)) ≤ F := by
    apply cancel_two_pow c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, seriesWt (m := m) (z ^ 2)
          (polePowerWt p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a)))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * seriesWt (m := m) (z ^ 2)
          (polePowerWt p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => hpole e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [tsum_inv_two_sum]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3
  have hlt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtop (by norm_num)
  by_contra hcon
  push Not at hcon
  have hle : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => expWt (slotPowerWt p i) a < l * T)
        + ∑ i : Fin n, seriesWt (m := m) (z ^ 2) (levelPowerWt p)
          (fun a => (l + (b + 1 + 2 * c')) * T < expWt (slotPowerWt p i) a)
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, seriesWt (m := m) (z ^ 2) (polePowerWt p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd hlt (not_lt.2 hle)

end SeriesEstimates

section KernelAssembly
variable {n m l c T : ℕ} {k : Type*} [CommRing k]

-- Project 11 · Q.M85062 · lines 15–116
private def slotCoordEmb (n m : ℕ) : Fin n × Fin (m + 1) ↪ SlotCoord n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

private def expVecToMulti {n m : ℕ} (a : ExpVec n m) : SlotCoord n →₀ ℕ :=
  Finsupp.embDomain (slotCoordEmb n m) (Finsupp.equivFunOnFinite.symm a)

private theorem expVecToMulti_inj : Function.Injective (expVecToMulti (n := n) (m := m)) :=
  fun _ _ h => Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

private theorem expVecToMulti_apply (a : ExpVec n m) (v : Fin n × Fin (m + 1)) :
    expVecToMulti a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (slotCoordEmb n m) _ v).trans (by simp)

private theorem weight_expVecToMulti (w : SlotCoord n → ℕ) (a : ExpVec n m) :
    Finsupp.weight w (expVecToMulti a) = expWt w a := by
  rw [Finsupp.weight_apply, expVecToMulti, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [expWt, smul_eq_mul]
  rfl

private theorem exists_expVecToMulti_of_le {d : SlotCoord n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) :
    ∃ a : ExpVec n m, expVecToMulti a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact expVecToMulti_apply (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [expVecToMulti, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, hv⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hv
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

private theorem exists_expVecToMulti_of_supported {Q : MvPolynomial (SlotCoord n) k}
    (hQ : Q ∈ supported k {v : SlotCoord n | v.2 ≤ m}) {d : SlotCoord n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : ExpVec n m, expVecToMulti a = d :=
  exists_expVecToMulti_of_le fun v hv => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hv⟩))

private theorem expWt_headSlotWt (a : ExpVec n m) (i : Fin n) :
    expWt (headSlotWt i) a = a (i, 0) := by
  rw [expWt, Fintype.sum_eq_single (i, 0)]
  · simp [headSlotWt]
  · intro v hv
    have : ((v.1, v.2.val) : SlotCoord n) ≠ (i, 0) := by
      intro h; apply hv; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [headSlotWt, this]

private theorem expWt_sumPowerWt (p : ℕ) (a : ExpVec n m) :
    expWt (sumPowerWt p) a = ∑ i, expWt (slotPowerWt p i) a := by
  simp only [expWt, sumPowerWt, slotPowerWt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem upperBound_monomial_expVec (w : SlotCoord n → ℕ) (a : ExpVec n m) :
    upperBoundPoly w (expWt w a) (monomial (expVecToMulti a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), weight_expVecToMulti]

private def expPoly (u : ExpVec n m →₀ k) : MvPolynomial (SlotCoord n) k :=
  ∑ a ∈ u.support, monomial (expVecToMulti a) (u a)

private theorem coeff_expPoly (u : ExpVec n m →₀ k) (a : ExpVec n m) :
    AddMonoidAlgebra.coeff (expPoly u) (expVecToMulti a) = u a := by
  classical
  rw [expPoly, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, ite_eq_right]
    exact fun h => hb (expVecToMulti_inj h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem expPoly_ne_zero {u : ExpVec n m →₀ k} (hu : u ≠ 0) : expPoly u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_expPoly u a, h]
  simp

private theorem expPoly_supported (u : ExpVec n m →₀ k) :
    expPoly u ∈ supported k {v : SlotCoord n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hv
  obtain ⟨d, hd, hv'⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), expVecToMulti, Finsupp.support_embDomain,
    Finset.mem_map] at hv'
  obtain ⟨w, _, rfl⟩ := hv'
  exact Nat.le_of_lt_succ w.2.2

private theorem coeff_algHom_expPoly (φ : MvPolynomial (SlotCoord n) k →ₐ[k] MvPolynomial (SlotCoord n) k)
    (u : ExpVec n m →₀ k) (d : SlotCoord n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (expPoly u)) d =
      u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (expVecToMulti a) 1)) d := by
  rw [expPoly, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (expVecToMulti a) (u a) = u a • monomial (expVecToMulti a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

-- Project 11 · Q.M85062 · lines 118–224
private abbrev LowRow (p n m l T : ℕ) :=
  Σ i : Fin n, {a : ExpVec n m // expWt (slotPowerWt p i) a < l * T}
private abbrev HighRow (p n m l c T : ℕ) :=
  Σ i : Fin n, {a : ExpVec n m // (l + c) * T < expWt (slotPowerWt p i) a}
private abbrev PoleRow (p n m l c T : ℕ) :=
  Σ (e : Fin n → ℕ) (i0 : Fin n),
    {a : ExpVec n m // (∀ i, l * T ≤ a (i, 0)) ∧
      (l + c) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a}
private abbrev AllRows (p n m l c T : ℕ) :=
  LowRow p n m l T ⊕ HighRow p n m l c T ⊕ PoleRow p n m l c T

private def rowWeight (p n m l c T : ℕ) : AllRows p n m l c T → ℕ
  | .inl x => expWt (levelPowerWt p) x.2.1
  | .inr (.inl x) => expWt (levelPowerWt p) x.2.1
  | .inr (.inr x) => expWt (polePowerWt p) x.2.2.1

private def rowMatrix (p n m l c T : ℕ) [Fact p.Prime] {k : Type*} [CommRing k]
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) : AllRows p n m l c T → ExpVec n m → k
  | .inl x, a' =>
      AddMonoidAlgebra.coeff (evSlots k (applyFrame B (wittCoordVars p k)) (monomial (expVecToMulti a') 1))
        (expVecToMulti x.2.1)
  | .inr (.inl x), a' =>
      AddMonoidAlgebra.coeff (evSlots k (applyFrame B (wittCoordVars p k)) (monomial (expVecToMulti a') 1))
        (expVecToMulti x.2.1)
  | .inr (.inr x), a' =>
      AddMonoidAlgebra.coeff
        (evSlots k (applyFrame B (shiftProdVec p x.1 x.2.1 (X : SlotCoord n → MvPolynomial (SlotCoord n) k)))
          (monomial (expVecToMulti a') 1))
        (expVecToMulti x.2.2.1)

private theorem tsum_subtype_seriesWt (x : ℝ≥0∞) (w : SlotCoord n → ℕ) (P : ExpVec n m → Prop) :
    ∑' a : {a : ExpVec n m // P a}, x ^ expWt w a.1 = seriesWt x w P := by
  rw [seriesWt]
  exact (tsum_subtype {a | P a} (fun a => x ^ expWt w a)).trans (tsum_congr fun _ => rfl)

private theorem rowMass_eq (p n m l c T : ℕ) (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × AllRows p n m l c T, x ^ rowWeight p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, seriesWt (m := m) x (levelPowerWt p) (fun a => expWt (slotPowerWt p i) a < l * T)
        + ∑ i : Fin n, seriesWt (m := m) x (levelPowerWt p)
            (fun a => (l + c) * T < expWt (slotPowerWt p i) a)
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, seriesWt (m := m) x (polePowerWt p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + c) * T + 2 * T * ∑ i, e i < expWt (tailPowerWt p i0) a)) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_subtype_seriesWt x (levelPowerWt p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_subtype_seriesWt x (levelPowerWt p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => tsum_subtype_seriesWt x (polePowerWt p) _

private theorem rowMatrix_weight_le {p n m l c T : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : AllRows p n m l c T)
    (a' : ExpVec n m) (h : rowMatrix p n m l c T B cc a' ≠ 0) :
    rowWeight p n m l c T cc ≤ expWt (levelPowerWt p) a' := by
  rcases cc with x | x | x
  · have := upperBound_ev_wittCoordVars B (upperBound_monomial_expVec (k := k) (levelPowerWt p) a')
      _ (mem_support_iff.2 h)
    rwa [weight_expVecToMulti] at this
  · have := upperBound_ev_wittCoordVars B (upperBound_monomial_expVec (k := k) (levelPowerWt p) a')
      _ (mem_support_iff.2 h)
    rwa [weight_expVecToMulti] at this
  · have := upperBound_ev_shiftProdVec B x.1 x.2.1
      (upperBound_monomial_expVec (k := k) (levelPowerWt p) a') _ (mem_support_iff.2 h)
    rwa [weight_expVecToMulti] at this

private theorem kernel_up {p n m l c T : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {B : Matrix (Fin n) (Fin n) (WittVector p k)} {u : ExpVec n m →₀ k}
    (hu : ∀ cc, (u.sum fun a t => t * rowMatrix p n m l c T B cc a) = 0) (i : Fin n) :
    upperBoundPoly (slotPowerWt p i) ((l + c) * T)
      (evSlots k (applyFrame B (wittCoordVars p k)) (expPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_expVecToMulti_of_supported
    (evSlots_supported (wittCoordVars_supported m) B (expPoly_supported u)) hd
  rw [weight_expVecToMulti]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_algHom_expPoly]
  exact hu (.inr (.inl ⟨i, a, h⟩))

private theorem kernel_lo {p n m l c T : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {B : Matrix (Fin n) (Fin n) (WittVector p k)} {u : ExpVec n m →₀ k}
    (hu : ∀ cc, (u.sum fun a t => t * rowMatrix p n m l c T B cc a) = 0) (i : Fin n) :
    lowerBoundPoly (slotPowerWt p i) (l * T)
      (evSlots k (applyFrame B (wittCoordVars p k)) (expPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_expVecToMulti_of_supported
    (evSlots_supported (wittCoordVars_supported m) B (expPoly_supported u)) hd
  rw [weight_expVecToMulti]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_algHom_expPoly]
  exact hu (.inl ⟨i, a, h⟩)

private theorem kernel_pole {p n m l c T : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {B : Matrix (Fin n) (Fin n) (WittVector p k)} {u : ExpVec n m →₀ k}
    (hu : ∀ cc, (u.sum fun a t => t * rowMatrix p n m l c T B cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    upperBoundPoly (tailPowerWt p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (evSlots k (applyFrame B (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k)))
        (expPoly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_expVecToMulti_of_supported
    (evSlots_supported (shiftProdVec_supported m e i0) B (expPoly_supported u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := lowerBound_shiftProdVec_of_slotPowerWt B e i0 i (kernel_lo hu i) _ hd
    rwa [weight_expVecToMulti, expWt_headSlotWt] at this
  rw [weight_expVecToMulti]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_algHom_expPoly]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

-- Project 11 · P.M89810 · lines 12–40
private theorem exists_auxSlotPoly {n q c m l : ℕ} (h : MultiSlotMarginProp n (q + 1) c m l)
    (p : ℕ) [Fact p.Prime] (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k]
    [CharP k p] (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, AuxSlotProp B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, lowerBoundPoly (slotPowerWt p i) (l * T)
        (evSlots k (applyFrame (B' b) (wittCoordVars p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_kernel_of_weighted_lt (A := ExpVec n m)
    (C := Option (Fin q) × AllRows p n m l c T) (k := k)
    (fun a => expWt (levelPowerWt p) a) (fun cc => rowWeight p n m l c T cc.2) hx0 hx1
    (by rw [rowMass_eq]; simpa [seriesWt] using hx)
    (fun cc a' => rowMatrix p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => rowMatrix_weight_le _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * rowMatrix p n m l c T
      (1 : Matrix (Fin n) (Fin n) (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * rowMatrix p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨expPoly u, ⟨expPoly_ne_zero hu0, expPoly_supported u, ?_, fun b i => kernel_up (hsome b) i,
    fun b e i0 i => lowerBound_shiftProdVec_of_slotPowerWt (B' b) e i0 i (kernel_lo (hsome b) i),
    fun b e i0 => kernel_pole (hsome b) e i0⟩, fun b i => kernel_lo (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_expVecToMulti_of_supported (expPoly_supported u) hd
  have hup : ∀ i, expWt (slotPowerWt p i) a ≤ (l + c) * T := fun i => by
    have := kernel_up hnone i (expVecToMulti a) (by
      rwa [show applyFrame (1 : Matrix (Fin n) (Fin n) (WittVector p k)) (wittCoordVars p k) =
          wittCoordVars p k by simp [applyFrame], evSlots_wittCoordVars])
    rwa [weight_expVecToMulti] at this
  rw [weight_expVecToMulti, expWt_sumPowerWt]
  calc ∑ i, expWt (slotPowerWt p i) a ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hup i
    _ = n * ((l + c) * T) := by simp

end KernelAssembly

section LocalizationDivisibility

-- Project 11 · Q.M38002 · lines 30–142
private def poleAddSubgroup {k : Type*} [Field k] (a : k) (x : ℤ) : AddSubgroup (RatFunc k) where
  carrier := {c | ∃ f g : k[X], g.eval a ≠ 0 ∧
    c * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ x *
      algebraMap k[X] (RatFunc k) g = algebraMap k[X] (RatFunc k) f}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * g' + f' * g, g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    simp only [map_add, map_mul]
    linear_combination (algebraMap k[X] (RatFunc k) g') * h1 + (algebraMap k[X] (RatFunc k) g) * h2
  neg_mem' := by
    rintro c ⟨f, g, hg, h⟩
    refine ⟨-f, g, hg, ?_⟩
    simp only [map_neg]
    linear_combination -h

private theorem algebraMap_X_sub_C_ne_zero {k : Type*} [Field k] (a : k) :
    algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (Polynomial.X_sub_C_ne_zero a)

private def poleFiltration {k : Type*} [Field k] (a : k) : Filtration (RatFunc k) where
  F := poleAddSubgroup a
  one := ⟨1, 1, by simp, by simp⟩
  mul := by
    rintro x y c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * f', g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [zpow_add₀ (algebraMap_X_sub_C_ne_zero a)]
    simp only [map_mul]
    linear_combination (d * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ y *
      algebraMap k[X] (RatFunc k) g') * h1 + algebraMap k[X] (RatFunc k) f * h2

private def filtrationIsUnit {K : Type*} [Field K] (Φ : Filtration K) (c : K) : Prop :=
  c ≠ 0 ∧ c ∈ Φ.F 0 ∧ c⁻¹ ∈ Φ.F 0

private structure IsLocalFiltration {K : Type*} [Field K] (Φ : Filtration K) (τ : K) : Prop where
  mono : Monotone Φ.F
  ne : τ ≠ 0
  mem : τ ∈ Φ.F (-1)
  inv : τ⁻¹ ∈ Φ.F 1
  loc : ∀ c d, filtrationIsUnit Φ c → d ∈ Φ.F (-1) → filtrationIsUnit Φ (c + d)

private theorem exists_localFiltration_ratFunc {k : Type*} [Field k] (a : k) :
    ∃ Φ : Filtration (RatFunc k),
      IsLocalFiltration Φ (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a)) ∧
      (∀ f : k[X], algebraMap k[X] (RatFunc k) f ∈ Φ.F 0) ∧
      (∀ f : k[X], f.eval a ≠ 0 → filtrationIsUnit Φ (algebraMap k[X] (RatFunc k) f)) ∧
      ∀ (f : k[X]) (M : ℕ), algebraMap k[X] (RatFunc k) f ∈ Φ.F (-(M : ℤ)) →
        (Polynomial.X - Polynomial.C a) ^ M ∣ f := by
  classical
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := RatFunc.algebraMap_injective k
  have hτ : (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) ≠ 0 :=
    algebraMap_X_sub_C_ne_zero a
  refine ⟨poleFiltration a, ⟨?_, hτ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy c hc
    obtain ⟨f, g, hg, h⟩ := hc
    obtain ⟨m, rfl⟩ := Int.le.dest hxy
    refine ⟨f * (Polynomial.X - Polynomial.C a) ^ m, g, hg, ?_⟩
    rw [zpow_add₀ hτ, zpow_natCast, map_mul, map_pow]
    linear_combination ((algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a)) ^ m * h
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_neg_one, mul_inv_cancel₀ hτ]; simp
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_one, inv_mul_cancel₀ hτ]; simp
  · rintro c d ⟨hc0, ⟨f, g, hg, h1⟩, ⟨f', g', hg', h2⟩⟩ ⟨f'', g'', hg'', h3⟩
    simp only [zpow_zero, mul_one] at h1 h2
    rw [zpow_neg_one] at h3
    have hff : f * f' = g * g' := by
      apply hinj
      rw [map_mul, map_mul, ← h1, ← h2]
      field_simp
    have hfa : f.eval a ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval a) hff
      rw [Polynomial.eval_mul, Polynomial.eval_mul, h0, zero_mul] at this
      exact mul_ne_zero hg hg' this.symm
    set N := f * g'' + (Polynomial.X - Polynomial.C a) * f'' * g with hN
    have hNa : N.eval a ≠ 0 := by
      simp only [hN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      exact mul_ne_zero hfa hg''
    have hsum : (c + d) * (algebraMap k[X] (RatFunc k)) (g * g'') =
        (algebraMap k[X] (RatFunc k)) N := by
      have hd : d * (algebraMap k[X] (RatFunc k)) g'' =
          (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) *
            (algebraMap k[X] (RatFunc k)) f'' := by
        rw [← h3]; field_simp
      simp only [hN, map_add, map_mul]
      linear_combination ((algebraMap k[X] (RatFunc k)) g'') * h1 +
        ((algebraMap k[X] (RatFunc k)) g) * hd
    have hg0 : (algebraMap k[X] (RatFunc k)) (g * g'') ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => by
        have := congrArg (Polynomial.eval a) h0
        rw [Polynomial.eval_mul, Polynomial.eval_zero] at this
        exact mul_ne_zero hg hg'' this)
    have hN0 : (algebraMap k[X] (RatFunc k)) N ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hNa (by rw [h0, Polynomial.eval_zero]))
    have hcd : c + d ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsum; exact hN0 hsum.symm
    refine ⟨hcd, ⟨N, g * g'', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg'', ?_⟩,
      ⟨g * g'', N, hNa, ?_⟩⟩
    · rw [zpow_zero, mul_one, hsum]
    · rw [zpow_zero, mul_one, ← hsum]; field_simp
  · intro f; exact ⟨f, 1, by simp, by simp⟩
  · intro f hf
    have hf0 : (algebraMap k[X] (RatFunc k)) f ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hf (by rw [h0, Polynomial.eval_zero]))
    exact ⟨hf0, ⟨f, 1, by simp, by simp⟩,
      ⟨1, f, hf, by rw [zpow_zero, mul_one, inv_mul_cancel₀ hf0, map_one]⟩⟩
  · rintro f M ⟨f1, g1, hg1, h⟩
    have hfg : f * g1 = (Polynomial.X - Polynomial.C a) ^ M * f1 := by
      apply hinj
      rw [map_mul, map_mul, map_pow, ← h, zpow_neg, zpow_natCast]
      field_simp
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a) g1 :=
      (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.2
        (fun hd => hg1 (Polynomial.dvd_iff_isRoot.1 hd))
    exact (hcop.pow_left).dvd_of_dvd_mul_right ⟨f1, hfg⟩

-- Project 11 · Q.M43683 · lines 16–183
section ShiftUnitDecomposition
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : Filtration K} {τ : K}

private theorem coeff_zero_pow {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem truncate_pow_mod {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (hv : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    truncate_unit_pow hv, one_pow, mul_one]

omit [Fact p.Prime] in
private theorem unitVector_of_coeff_zero_eq_one {S : Type*} [CommRing S] (a : WittVector p S)
    (ha : a.coeff 0 = 1) : unitVector p (fun j => a.coeff j) = a := by
  ext j
  simp only [unitVector, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

private theorem exists_shiftProdVec_decomposition (hΦ : IsLocalFiltration Φ τ) {m E : ℕ}
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZ : DegreeBound Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, DegreeBound Φ 0 m (S i))
    (hS0 : ∀ i, filtrationIsUnit Φ ((S i).coeff 0)) (hη : ∀ i, DegreeBound Φ (-(E : ℤ)) m (η i)) :
    ∃ y : SlotCoord n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (tailPowerWt p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (shiftProdVec p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let Tr : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have htinv : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have hZeq : Z = t τ * u := by rw [hu, ← mul_assoc, htinv, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, hZ0,
      inv_mul_cancel₀ hΦ.ne]
  have huDeg : DegreeBound Φ 1 m u := by
    have := (DegreeBound.teichmuller (m := m) hΦ.inv).mul hZ
    simpa using this
  have huLev : LevelBound Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (huDeg j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have hpm : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have huCancel : ∀ r : ℕ, Tr (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, truncate_unit_pow hu0, one_pow]
  have hupowDeg : ∀ r : ℕ, DegreeBound Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (LevelBound.pow hm huLev ((p ^ m - 1) * r)).toDegreeBound hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have hζDeg : ∀ i, DegreeBound Φ (-1) m (ζ i) := by
    intro i
    have h := ((DegreeBound.pow (DegreeBound.teichmuller (m := m) hΦ.inv) (e i)).mul
      (hupowDeg (e i))).mul (hη i)
    refine DegreeBound.mono hm h ?_
    have := hE i
    omega
  have hηCancel : ∀ i, Tr (t τ ^ e i * u ^ e i * ζ i) = Tr (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i =
        (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, htinv, one_pow, one_mul, map_mul, huCancel, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have hS'Deg : ∀ i, DegreeBound Φ 0 m (S' i) :=
    fun i => (hS i).add ((hζDeg i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have hσUnit : ∀ i, filtrationIsUnit Φ (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using hζDeg i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with hv
  have hv0 : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [hv, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (hσUnit i).1
  have hvDeg : ∀ i, DegreeBound Φ 0 m (v i) := by
    intro i
    simpa using (DegreeBound.teichmuller (m := m) (hσUnit i).2.2).mul (hS'Deg i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with hlam
  have hrewrite : ∀ i, Tr (Z ^ e i * S i + η i) = Tr (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (hσUnit i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [hlam, t]; rw [map_mul, map_pow]
      rw [this]; simp only [hv, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, hηCancel, hZeq, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with he'
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have htotpos : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [he', ← pow_succ', Nat.sub_add_cancel htotpos]
    exact this
  set ρ := v i0 ^ e' with hρ
  have hρ0 : ρ.coeff 0 = 1 := by rw [hρ, coeff_zero_pow, hv0, one_pow]
  set u' := u * ρ with hu'
  have hu'0 : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, hρ0, one_mul]
  have hu'Deg : DegreeBound Φ 1 m u' := by
    simpa using huDeg.mul (DegreeBound.pow (hvDeg i0) e' : DegreeBound Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have hv'0 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, hv0, coeff_zero_pow, hρ0, one_pow, one_mul]
  have hv'Deg : ∀ i, DegreeBound Φ 0 m (v' i) := by
    intro i
    simpa using (hvDeg i).mul (DegreeBound.pow (DegreeBound.pow (hvDeg i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : SlotCoord n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, ite_true, hlam]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (hσUnit i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, ite_eq_right hj0, tailPowerWt]
    by_cases hi : i = i0
    · subst hi
      simp only [ite_true, true_and, ite_eq_left hj0]
      simpa using hu'Deg j hjm
    · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi]
      simpa using hv'Deg i j hjm
  · intro i
    have hu'vec : unitVector p (fun j => y (i0, j)) = u' := by
      rw [← unitVector_of_coeff_zero_eq_one u' hu'0]; ext j
      rcases j with _ | j
      · simp [unitVector, WittVector.coeff_mk]
      · simp [unitVector, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [hrewrite i]
    simp only [shiftProdVec, hu'vec, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [ite_eq_left rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        truncate_pow_mod (hv0 i) (e' * e i), mul_comm e' (e i), hee, ← truncate_pow_mod (hv0 i), pow_one]
      simp only [Tr, t, mul_assoc]
    · have hv'vec : unitVector p (fun j => y (i, j)) = v' i := by
        rw [← unitVector_of_coeff_zero_eq_one (v' i) (hv'0 i)]; ext j
        rcases j with _ | j
        · simp [unitVector, WittVector.coeff_mk]
        · simp [unitVector, WittVector.coeff_mk, y, hi]
      rw [ite_eq_right hi, hv'vec, hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, truncate_unit_pow hρ0, one_pow, mul_one]

end ShiftUnitDecomposition

-- Project 11 · Q.M63779 · lines 17–86
private def shiftedExpWeight (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : SlotCoord n) : ℤ :=
  (tailPowerWt p i0 v : ℤ) - ∑ i, (e i : ℤ) * (headSlotWt i v : ℤ)

private theorem weight_shiftedExpWeight {p n : ℕ} (e : Fin n → ℕ) (i0 : Fin n)
    (a : SlotCoord n →₀ ℕ) :
    Finsupp.weight (shiftedExpWeight p e i0) a =
      (Finsupp.weight (tailPowerWt p i0) a : ℤ) -
        ∑ i, (e i : ℤ) * (Finsupp.weight (headSlotWt i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, shiftedExpWeight, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

private theorem shiftedExpWeight_zero {p n : ℕ} (e : Fin n → ℕ) (i0 i : Fin n) :
    shiftedExpWeight p e i0 (i, 0) = -(e i : ℤ) := by
  simp [shiftedExpWeight, tailPowerWt, headSlotWt]

private theorem shiftedExpWeight_pos {p n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : SlotCoord n)
    (hv : v.2 ≠ 0) : shiftedExpWeight p e i0 v = (tailPowerWt p i0 v : ℤ) := by
  have : ∀ i : Fin n, headSlotWt i v = 0 := fun i => by
    simp only [headSlotWt]; rw [ite_eq_right]; rintro rfl; exact hv rfl
  simp [shiftedExpWeight, this]

private theorem evSlots_pole_filtration {p n : ℕ} [Fact p.Prime] {k K : Type*} [Field k]
    [CharP k p] [Field K] [CharP K p] [Algebra k K] {Φ : Filtration K} {τ : K}
    (hΦ : IsLocalFiltration Φ τ) (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0)
    {β : Type*} {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ}
    {P : MvPolynomial (SlotCoord n) k} (hP : AuxSlotProp B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZ : DegreeBound Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, DegreeBound Φ 0 m (S i))
    (hS0 : ∀ i, filtrationIsUnit Φ ((S i).coeff 0))
    (hηAll : ∀ i, DegreeBound Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    evSlots k (applyFrame (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hyTail, htrunc⟩ :=
    exists_shiftProdVec_decomposition hΦ he hE hZ hZ0 hS hS0 hηAll
  have htruncFrame : ∀ i, WittVector.truncate (m + 1) (applyFrame (B' b) (fun i => Z ^ e i * S i + η i) i) =
      WittVector.truncate (m + 1) (applyFrame (B' b) (shiftProdVec p e i0 y) i) := fun i => by
    simp only [applyFrame, Matrix.mulVec, dotProduct, map_sum, map_mul, htrunc]
  rw [evSlots_congr_truncate hP.supp htruncFrame]
  set Q := evSlots k (applyFrame (B' b) (shiftProdVec p e i0 (X : SlotCoord n → MvPolynomial (SlotCoord n) k))) P with hQ
  have h1 : evSlots k (applyFrame (B' b) (shiftProdVec p e i0 y)) P = aeval y Q := by
    rw [hQ, map_evSlots]
    congr 2
    funext i
    rw [map_applyFrame (aeval y : MvPolynomial (SlotCoord n) k →ₐ[k] K) (B' b)]
    congr 2
    funext j
    rw [map_shiftProdVec]
    have hyX : (fun v : SlotCoord n => ((aeval y : MvPolynomial (SlotCoord n) k →ₐ[k] K) :
        MvPolynomial (SlotCoord n) k →+* K) (X v)) = y := funext fun v => aeval_X y v
    rw [hyX]
  rw [h1]
  have hQs : Q ∈ supported k {v : SlotCoord n | v.2 ≤ m} :=
    evSlots_supported (shiftProdVec_supported m e i0) (B' b) hP.supp
  refine filtration_aeval_of_le Φ hΦ.mono hk (shiftedExpWeight p e i0) y _ Q ?_ ?_
  · intro v hv
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) hv
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [shiftedExpWeight_zero]; exact hy0 i
    · rw [shiftedExpWeight_pos e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact hyTail i j hj hvm
  · intro a ha
    rw [weight_shiftedExpWeight]
    have hpole := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (headSlotWt i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have hloZ : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (headSlotWt i) a : ℤ) := by
      exact_mod_cast hlo
    have hpoleZ : (Finsupp.weight (tailPowerWt p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast hpole
    rw [Nat.cast_sub hM]
    linarith

end LocalizationDivisibility

section GradingAndMain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

-- Project 11 · P.M89810 · lines 51–164
private theorem isWeightedHomogeneous_aeval {σ τ R : Type} [CommRing R] {M : Type} [AddCommMonoid M]
    {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ R}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {P : MvPolynomial σ R} {n : M}
    (hP : P.IsWeightedHomogeneous w n) : (aeval g P).IsWeightedHomogeneous w' n := by
  classical
  rw [P.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hP (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aeval_weightedHomogeneousComponent {σ τ R : Type} [CommRing R] {M : Type}
    [AddCommMonoid M] {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ R}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (P : MvPolynomial σ R) :
    aeval g (weightedHomogeneousComponent w n P) = weightedHomogeneousComponent w' n (aeval g P) := by
  classical
  refine MvPolynomial.induction_on' P (fun a c => ?_) (fun P S hP hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := isWeightedHomogeneous_aeval hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hP, hS]

private theorem support_weightedHomogeneousComponent_subset {σ R : Type} [CommRing R] {M : Type}
    [AddCommMonoid M] (w : σ → M) (n : M) (P : MvPolynomial σ R) :
    (weightedHomogeneousComponent w n P).support ⊆ P.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

private def gradedFiltration (R : Type) [CommRing R] {σ : Type} (w : σ → ℤ) :
    Filtration (MvPolynomial σ R) where
  F z := (weightedHomogeneousSubmodule R w z).toAddSubgroup
  one := isWeightedHomogeneous_one R w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_gradedFiltration {σ : Type} {R : Type} [CommRing R] {w : σ → ℤ} {z : ℤ}
    {P : MvPolynomial σ R} :
    P ∈ (gradedFiltration R w).F z ↔ P.IsWeightedHomogeneous w z := Iff.rfl

private def coordIntWt (p : ℕ) {ι : Type} {dep : ι → ℕ} : WittCoordIdx dep → ℤ :=
  fun v => (p : ℤ) ^ v.1.2

private def shiftSlotIntWt (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : WittCoordIdx dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem wittMatrixFamily_eq_applyFrame (m N : ℕ) (B : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittMatrixFamily p K m N B = applyFrame B (wittVariables p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittMatrixFamily, applyFrame, Matrix.mulVec, dotProduct, Matrix.map_apply,
    mapCoefficients, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem degreeBound_wittVariables_graded (m N : ℕ) (l : Fin N) :
    DegreeBound (gradedFiltration K (coordIntWt p (dep := fun _ : Fin N => m + 1))) 1 m
      (wittVariables p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj),
    mem_gradedFiltration, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem isWeightedHomogeneous_wittMatrixFamily (m N : ℕ)
    (B : Matrix (Fin N) (Fin N) (WittVector p K)) (v : WittCoordIdx fun _ : Fin N => m + 1) :
    ((wittMatrixFamily p K m N B v.1.1).coeff v.1.2).IsWeightedHomogeneous
      (coordIntWt p) (coordIntWt p v) := by
  have h := DegreeBound.applyFrame (k := K) (S := WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (Φ := gradedFiltration K (coordIntWt p)) (fun c => isWeightedHomogeneous_C _ c) B
    (fun l => degreeBound_wittVariables_graded m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_gradedFiltration, one_mul] at h
  rw [wittMatrixFamily_eq_applyFrame]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem degreeBound_shiftVarZero (m N : ℕ) :
    DegreeBound (gradedFiltration K (shiftSlotIntWt p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj),
    mem_gradedFiltration, zero_mul]
  have h := isWeightedHomogeneous_X K (shiftSlotIntWt p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [shiftSlotIntWt] using h

omit [Fact (Nat.Prime p)] in
private theorem degreeBound_shiftVarSucc (m N : ℕ) (i : Fin N) :
    DegreeBound (gradedFiltration K (shiftSlotIntWt p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj),
    mem_gradedFiltration, one_mul]
  have h := isWeightedHomogeneous_X K (shiftSlotIntWt p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [shiftSlotIntWt, Fin.succ_ne_zero] using h

private theorem isWeightedHomogeneous_monomialShiftFamily (m N : ℕ) (e : Fin N → ℕ)
    (v : WittCoordIdx fun _ : Fin N => m + 1) :
    ((monomialShiftFamily p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous
      (shiftSlotIntWt p) (coordIntWt p v) := by
  have h := ((degreeBound_shiftVarZero (K := K) (p := p) m N).pow (e v.1.1)).mul
    (degreeBound_shiftVarSucc m N v.1.1) v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_gradedFiltration, mul_zero, zero_add, one_mul] at h
  exact h

private theorem evalWitt_wittMatrixFamily_component (m N : ℕ)
    (B : Matrix (Fin N) (Fin N) (WittVector p K)) (n : ℤ)
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1) :
    evalWitt K _ (wittMatrixFamily p K m N B) (weightedHomogeneousComponent (coordIntWt p) n P) =
      weightedHomogeneousComponent (coordIntWt p) n (evalWitt K _ (wittMatrixFamily p K m N B) P) :=
  aeval_weightedHomogeneousComponent (isWeightedHomogeneous_wittMatrixFamily m N B) n P

private theorem evalWitt_monomialShiftFamily_component (m N : ℕ) (e : Fin N → ℕ) (n : ℤ)
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1) :
    evalWitt K _ (monomialShiftFamily p K m N e)
        (weightedHomogeneousComponent (coordIntWt p) n P) =
      weightedHomogeneousComponent (shiftSlotIntWt p) n
        (evalWitt K _ (monomialShiftFamily p K m N e) P) :=
  aeval_weightedHomogeneousComponent (isWeightedHomogeneous_monomialShiftFamily m N e) n P

-- Project 11 · P.M89810 · lines 170–318
private theorem eval_evSlots_wittMatrix {S : Type} [CommRing S] [Algebra K S]
    (φ : (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S)
    (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (B : Matrix (Fin N) (Fin N) (WittVector p K))
    (Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1) :
    φ (evalWitt K _ (wittMatrixFamily p K m N B) Q) =
      evSlots K (applyFrame B z) (rename (fun v : WittCoordIdx (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [map_evalWitt, evSlots_rename]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  rw [wittMatrixFamily_eq_applyFrame]
  change WittVector.truncate (m + 1)
    (WittVector.map (φ : (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* S)
      (applyFrame B (wittVariables p (fun _ : Fin N => m + 1) K) l)) = _
  have hmap : WittVector.map (φ : (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* S)
      (applyFrame B (wittVariables p (fun _ : Fin N => m + 1) K) l) =
      applyFrame B (fun i => WittVector.map (φ : (WittCoordinatePolynomial K fun _ : Fin N => m + 1) →+* S)
        (wittVariables p (fun _ : Fin N => m + 1) K i)) l :=
    map_applyFrame φ B (wittVariables p (fun _ : Fin N => m + 1) K) l
  rw [hmap]
  refine truncate_applyFrame B (fun i => truncate_eq_iff_lt.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem dvd_evSlots_pole [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (SlotCoord N) K}
    (hP : AuxSlotProp B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N}
    (he : ¬ p ∣ e i0) {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]}
    (hu : u.coeff 0 = Polynomial.X) (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      evSlots K (applyFrame (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, hRat0, hunit, hdvd⟩ := exists_localFiltration_ratFunc (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact hRat0 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hWcoeff : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun _ _ => rfl
  have hWDeg : ∀ a, DegreeBound Φ 0 m (W a) := fun a j _ => by rw [hWcoeff, zero_mul]; exact hRat0 _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := evSlots_pole_filtration (Z := W u) (S := fun i => W (y i)) (η := fun _ => 0)
    hΦ hk hP b he hE (hWDeg u) (by rw [hWcoeff, hu]) (fun i => hWDeg _)
    (fun i => hunit _ (hy i)) (fun _ => DegreeBound.zero) hM
  have hframeEq : (fun i => W (applyFrame (B' b) (fun i => u ^ e i * y i) i)) =
      applyFrame (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k))) i) := by
    funext i
    rw [hW, map_applyFrame φ]
    congr 2
    funext l
    simp
  rw [← hframeEq, ← map_evSlots φ] at key
  exact key

variable (K m N) in
private def extractHeadPoly :
    (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →ₐ[K]
      (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = headCoord m N then Polynomial.X else Polynomial.C (X v)

private theorem eval_extractHeadPoly (Q : WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) :
    (extractHeadPoly K m N Q).eval (X (headCoord m N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [extractHeadPoly]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, extractHeadPoly, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem le_head_of_X_pow_dvd {Q : WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1}
    {M : ℕ} (h : Polynomial.X ^ M ∣ extractHeadPoly K m N Q)
    {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) :
    M ≤ a (headCoord m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (headCoord m N) ^ M * R.eval (X (headCoord m N)) := by
    rw [← eval_extractHeadPoly Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (headCoord m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev FracShiftPoly : Type := FractionRing (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def extractHeadFrac :
    (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (FracShiftPoly K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K
      (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) (FracShiftPoly K m N))).comp
    (extractHeadPoly K m N)

private theorem extractHeadFrac_eq (Q : WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) :
    extractHeadFrac K m N Q = (extractHeadPoly K m N Q).map (algebraMap _ (FracShiftPoly K m N)) :=
  rfl

private theorem le_head_of_frac_X_pow_dvd {Q : WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1}
    {M : ℕ} (h : Polynomial.X ^ M ∣ extractHeadFrac K m N Q)
    {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) :
    M ≤ a (headCoord m N) := by
  refine le_head_of_X_pow_dvd ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (FracShiftPoly K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem extractHeadFrac_headCoord : extractHeadFrac K m N (X (headCoord m N)) = Polynomial.X := by
  rw [extractHeadFrac_eq, extractHeadPoly, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem extractHeadFrac_eval_zero_ne {v : WittCoordIdx fun _ : Fin (N + 1) => m + 1}
    (hv : v ≠ headCoord m N) :
    (extractHeadFrac K m N (X v)).eval 0 ≠ 0 := by
  rw [extractHeadFrac_eq, extractHeadPoly, aeval_X, ite_eq_right hv, Polynomial.map_C,
    Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem map_wittVariables_coeff_zero {S : Type} [CommRing S]
    (φ : (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →+* S) (l : Fin (N + 1)) :
    (WittVector.map φ (wittVariables p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 =
      φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

private theorem headExponent_lower_of_auxSlot [CharP K p] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)}
    {Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1}
    (hP : AuxSlotProp B' m μ₁ μ₂ T (rename (fun v : WittCoordIdx (fun _ : Fin N => m + 1) => v.1) Q))
    (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (evalWitt K _ (monomialShiftFamily p K m N e)
      (evalWitt K _ (wittMatrixFamily p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (headCoord m N) := by
  refine le_head_of_frac_X_pow_dvd ?_ ha
  have h1 := eval_evSlots_wittMatrix ((extractHeadFrac K m N).comp
      (evalWitt K _ (monomialShiftFamily p K m N e)))
    (fun i => WittVector.map (extractHeadFrac K m N :
        (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →+* (FracShiftPoly K m N)[X])
      (monomialShiftFamily p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, evalWitt_X]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (extractHeadFrac K m N :
        (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →+* (FracShiftPoly K m N)[X])
      (monomialShiftFamily p K m N e i)) =
      fun i => WittVector.map (extractHeadFrac K m N :
          (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →+* (FracShiftPoly K m N)[X])
        (wittVariables p _ K 0) ^ e i *
        WittVector.map (extractHeadFrac K m N :
          (WittCoordinatePolynomial K fun _ : Fin (N + 1) => m + 1) →+* (FracShiftPoly K m N)[X])
          (wittVariables p _ K i.succ) := by
    funext i
    simp only [monomialShiftFamily, map_mul, map_pow]
  rw [h1, h2]
  refine dvd_evSlots_pole hP b he ?_ fun i => ?_
  · rw [map_wittVariables_coeff_zero]; exact extractHeadFrac_headCoord
  · rw [map_wittVariables_coeff_zero]
    exact extractHeadFrac_eval_zero_ne fun h => Fin.succ_ne_zero i
      (congrArg (fun w : WittCoordIdx (fun _ : Fin (N + 1) => m + 1) => w.1.1) h)

-- Project 11 · P.M89810 · lines 324–348
omit [Fact (Nat.Prime p)] in
private theorem coordIntWt_eq_slotPowerSum (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (coordIntWt p) a = (slotPowerSum p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, coordIntWt, slotPowerSum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

private theorem indexWeight_one_eq_coordIntWt (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p 1 a = (Finsupp.weight (coordIntWt p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := slotPowerSum_eq_indexWeight (p := p) a
  have h2 : (Finsupp.weight (coordIntWt p) a : ℝ) = (slotPowerSum p a : ℝ) := by
    exact_mod_cast coordIntWt_eq_slotPowerSum (p := p) a
  rw [h2, h1, mul_div_cancel_right₀ _ (pow_ne_zero m hp)]

omit [Fact (Nat.Prime p)] in
private theorem mapDomain_sumPowerWt (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (sumPowerWt p) (a.mapDomain fun v => v.1) = slotPowerSum p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [slotPowerSum, Finsupp.weight_apply, sumPowerWt]

-- Project 11 · P.M34780 · lines 113–124
private theorem indexWeight_indicator_eq (i : Fin N) (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p (indicatorWeight {i}) a =
      (Finsupp.weight (slotPowerWt p i) (a.mapDomain fun v => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [indicatorWeight, slotPowerWt, h, Finset.mem_singleton, ite_true, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  · simp [indicatorWeight, slotPowerWt, h]

private theorem mapDomain_mem_rename_support {R : WittCoordinatePolynomial K fun _ : Fin N => m + 1}
    {a : WittMultiIndex fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈
      (rename (fun v : WittCoordIdx (fun _ : Fin N => m + 1) => v.1) R).support := by
  have hinj : Function.Injective fun v : WittCoordIdx (fun _ : Fin N => m + 1) => v.1 :=
    Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha

-- Project 11 · P.M89810 · lines 350–402
theorem frameAuxiliaryPolySpec : FrameAuxiliaryPolySpec := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T B _ hr hb hc' hm hT
  have hA := multiSlotMargin N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := exists_auxSlotPoly hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K B
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_le hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (coordIntWt p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (coordIntWt p) n₀ Q, indexWeight p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (coordIntWt p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine mem_exactWeight_iff.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [indexWeight_one_eq_coordIntWt, indexWeight_one_eq_coordIntWt, ha.2]
  · have h := hP.deg _ (mapDomain_mem_rename_support ha₀)
    rw [mapDomain_sumPowerWt] at h
    have h0 : indexWeight p 1 a₀ = (slotPowerSum p a₀ : ℝ) / (p : ℝ) ^ m := by
      rw [slotPowerSum_eq_indexWeight, mul_div_cancel_right₀ _ hq.ne']
    rw [h0, div_le_iff₀ hq]
    calc (slotPowerSum p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) : ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [evalWitt_wittMatrixFamily_component]
    refine mem_weightAtLeast_iff.2 fun a ha => ?_
    have hmem := mapDomain_mem_rename_support (support_weightedHomogeneousComponent_subset _ _ _ ha)
    rw [eval_evSlots_wittMatrix (rename fun v : WittCoordIdx (fun _ : Fin N => m + 1) => v.1)
      (wittCoordVars p K) (fun i j hj => by simp only [wittCoordVars, WittVector.coeff_mk]; exact rename_X _ _)
      (B f) Q] at hmem
    have h := hlo f i _ hmem
    rw [indexWeight_indicator_eq, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he hebound
    rw [evalWitt_wittMatrixFamily_component, evalWitt_monomialShiftFamily_component,
      headExponentAtLeast, mem_restrictSupport_iff]
    intro a ha
    have ha' := support_weightedHomogeneousComponent_subset _ _ _ ha
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) ((hebound i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (headExponent_lower_of_auxSlot hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a ⟨(0, 0), Nat.succ_pos m⟩ : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    simp only [headCoord] at h'
    push_cast
    linarith

end GradingAndMain

end MultiSlotAux

end EffectiveSubspaceReading
