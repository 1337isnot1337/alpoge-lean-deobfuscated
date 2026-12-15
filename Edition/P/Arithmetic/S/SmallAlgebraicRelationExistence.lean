/- Reading edition
Proves monotonicity and multiplicativity of integral size, defines explicit counting
bounds, and uses a pigeonhole fibre argument to find a nonzero small polynomial relation
among small field elements.
-/

module
public import P.Arithmetic.I.IteratedDerivativesAndJacobianRelations

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial IntermediateField

namespace JacobianRelations

section sourceSiegel
variable {X s : ℕ}

theorem integralSize_mono (hIntegralSizeClosure : ComplexGrowthBoundProperties) (hX : 2 ≤ X) {a c : ℕ} {y : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (hac : a ≤ c) :
    HasComplexGrowthBound X c y := (hIntegralSizeClosure s X a c y y hX).1 h hac

theorem integralSize_mul (hIntegralSizeClosure : ComplexGrowthBoundProperties) (hX : 2 ≤ X) {a c : ℕ} {y y' : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y)
    (h' : HasComplexGrowthBound X c y') : HasComplexGrowthBound X (a + c) (y * y') := (hIntegralSizeClosure s X a c y y' hX).2.2.2.1 h h'

theorem integral_size_one_zero : HasComplexGrowthBound X 0 (1 : IntegralFunctionRing s) := by
  unfold HasComplexGrowthBound
  intro χ r _ _
  simp

theorem integralSize_pow (hIntegralSizeClosure : ComplexGrowthBoundProperties) (hX : 2 ≤ X) {a : ℕ} {y : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (n : ℕ) :
    HasComplexGrowthBound X (n * a) (y ^ n) := by
  induction n with
  | zero => simpa using integral_size_one_zero
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring]
    exact integralSize_mul hIntegralSizeClosure hX ih h

theorem integralSize_prod (hIntegralSizeClosure : ComplexGrowthBoundProperties) (hX : 2 ≤ X) {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → IntegralFunctionRing s)
    (h : ∀ i ∈ S, HasComplexGrowthBound X a (f i)) : HasComplexGrowthBound X (S.card * a) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using integral_size_one_zero
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (S.card + 1) * a = a + S.card * a by ring]
    exact integralSize_mul hIntegralSizeClosure hX (h i (Finset.mem_insert_self i S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem small_mono24 {σ : Type} {a c : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (h : Small2 X a P) (hac : a ≤ c) :
    Small2 X c P :=
  ⟨h.1.trans hac, h.2.trans (Nat.pow_le_pow_right (by omega) hac)⟩

def fibreCountBound (b : ℕ) : ℕ := 2 * (b + 1) ^ (2 * b + 1)

def coeffSizeBoundAux (b : ℕ) : ℕ := b * b + (b + 1) * fibreCountBound b * b

def coeffSizeBound (b : ℕ) : ℕ := coeffSizeBoundAux b + b

def relationBound2 (b : ℕ) : ℕ := 3 * (b + 1) * fibreCountBound b + coeffSizeBound b

def partialsBound (b : ℕ) : ℕ := relationBound2 b * relationBound2 b + relationBound2 b

theorem twice_coeff_count_le_fibre_count_pow {b : ℕ} (hsLeB3 : s ≤ b) :
    2 * ((b + 1) * (coeffSizeBound b + 1) ^ s) ≤ (fibreCountBound b + 1) ^ (s + 1) := by
  have hD : coeffSizeBound b + 1 ≤ (b + 1) ^ 2 * (fibreCountBound b + 1) := by
    have h : (b + 1) ^ 2 * (fibreCountBound b + 1) = coeffSizeBound b + 1 + ((b + 1) * fibreCountBound b + b) := by
      unfold coeffSizeBound coeffSizeBoundAux
      ring
    omega
  have hM : fibreCountBound b = 2 * (b + 1) * ((b + 1) ^ 2) ^ b := by
    unfold fibreCountBound
    rw [pow_succ, pow_mul]
    ring
  have hcs : ((b + 1) ^ 2) ^ s ≤ ((b + 1) ^ 2) ^ b := Nat.pow_le_pow_right (by positivity) hsLeB3
  calc 2 * ((b + 1) * (coeffSizeBound b + 1) ^ s) ≤ 2 * ((b + 1) * ((b + 1) ^ 2 * (fibreCountBound b + 1)) ^ s) := by
        gcongr
    _ = 2 * (b + 1) * ((b + 1) ^ 2) ^ s * (fibreCountBound b + 1) ^ s := by rw [mul_pow]; ring
    _ ≤ 2 * (b + 1) * ((b + 1) ^ 2) ^ b * (fibreCountBound b + 1) ^ s := by gcongr
    _ = fibreCountBound b * (fibreCountBound b + 1) ^ s := by rw [hM]
    _ ≤ (fibreCountBound b + 1) * (fibreCountBound b + 1) ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (fibreCountBound b + 1) ^ (s + 1) := by ring

theorem rpow_ratio_bound_le {m n : ℕ} {a c t : ℝ} (hmn : 2 * m ≤ n) (hm : 0 < m) (ha : a ≤ c) (hc : 1 ≤ c)
    (ht : t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m))) : t ≤ n * c := by
  have hmn' : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hmn'
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbase : 1 ≤ (n : ℝ) * max 1 a := by nlinarith [le_max_left 1 a]
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m)) := ht
    _ ≤ ((n : ℝ) * max 1 a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he
    _ = (n : ℝ) * max 1 a := Real.rpow_one _
    _ ≤ n * c := by
        gcongr
        exact max_le hc ha

theorem exists_small_relation (hIntegralSizeClosure : ComplexGrowthBoundProperties) (hHK : PolynomialBoundsOfComplexGrowth) (hMinpolyTraceNorm : MinpolyAndComplementaryFactorBounds)
    {b : ℕ} {Θ : IntegralFunctionRing s} (v : Option (Fin s) → (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) (hX : 2 ≤ X) (hsLeB3 : s ≤ b)
    (hΘ : HasComplexGrowthBound X b Θ) (hIndexWeightEq : (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ b) (hWitness : ∀ o, HasBoundedFractionRepresentation X b (v o)) :
    ∃ P : MvPolynomial (Option (Fin s)) ℤ, P ≠ 0 ∧ Small2 X (relationBound2 b) P ∧ aeval v P = 0 := by
  classical
  have hint : IsIntegral (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s) := Θ.2.tower_top
  haveI : FiniteDimensional (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ := adjoin.finiteDimensional hint
  have hIntegral : IsIntegral (IntegerPolynomialRing s) Θ := Algebra.IsIntegral.isIntegral Θ
  have hMinpolyDeg : (minpoly (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s)).natDegree ≤ b := by
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s)
      ((minpoly.monic hIntegral).map (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s))) ?_)) ?_
    · rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_subalgebra_coe, minpoly.aeval]
      rfl
    · rw [(minpoly.monic hIntegral).natDegree_map]
      exact hIndexWeightEq
  have hFinrank : Module.finrank (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ ≤ b := (adjoin.finrank hint).trans_le hMinpolyDeg
  have hMemAdjoin : (Θ : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ := mem_adjoin_simple_self (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s)
  simp only [HasBoundedFractionRepresentation] at hWitness
  choose y z hyMem58 hzMem46 hySize4 hHEval2 hZNonneg3 hyz using hWitness
  have hwK : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (fibreCountBound b + 1)),
      ((Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (fibreCountBound b - a o) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ := by
    intro k a
    push_cast
    exact mul_mem (pow_mem hMemAdjoin _) (prod_mem fun o _ => mul_mem (pow_mem (hyMem58 o) _) (pow_mem (hzMem46 o) _))
  have hwH : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (fibreCountBound b + 1)),
      HasComplexGrowthBound X (coeffSizeBoundAux b) (Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (fibreCountBound b - a o)) := by
    intro k a
    have hfac : ∀ o ∈ (Finset.univ : Finset (Option (Fin s))),
        HasComplexGrowthBound X (fibreCountBound b * b) (y o ^ (a o : ℕ) * z o ^ (fibreCountBound b - a o)) := by
      intro o _
      have h := integralSize_mul hIntegralSizeClosure hX (integralSize_pow hIntegralSizeClosure hX (hySize4 o) (a o : ℕ))
        (integralSize_pow hIntegralSizeClosure hX (hHEval2 o) (fibreCountBound b - a o))
      rwa [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)] at h
    have h := integralSize_mul hIntegralSizeClosure hX (integralSize_pow hIntegralSizeClosure hX hΘ (k : ℕ)) (integralSize_prod hIntegralSizeClosure hX Finset.univ _ hfac)
    refine integralSize_mono hIntegralSizeClosure hX h ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hk : (k : ℕ) ≤ b := Nat.lt_succ_iff.1 k.2
    have h1 : (k : ℕ) * b ≤ b * b := Nat.mul_le_mul_right _ hk
    have h2 : (s + 1) * (fibreCountBound b * b) ≤ (b + 1) * (fibreCountBound b * b) := Nat.mul_le_mul_right _ (by omega)
    calc (k : ℕ) * b + (s + 1) * (fibreCountBound b * b) ≤ b * b + (b + 1) * (fibreCountBound b * b) := Nat.add_le_add h1 h2
      _ = coeffSizeBoundAux b := by unfold coeffSizeBoundAux; ring
  have hCoeffExists : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (fibreCountBound b + 1)), ∃ P : IntegerPolynomialRing s,
      algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) P = Algebra.trace (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ ⟨_, hwK k a⟩ ∧
        HasComplexGrowthBound X (coeffSizeBoundAux b + b) (integralClosureInclusion P) :=
    fun k a => (hMinpolyTraceNorm X (coeffSizeBoundAux b) b s (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ _ (hwK k a) hX hFinrank (hwH k a)).2.2.1
  choose P hTraceP hPSize2 using hCoeffExists
  have hPc : ∀ k a, (P k a).totalDegree ≤ coeffSizeBound b ∧ ∀ m, ((P k a).coeff m).natAbs ≤ X ^ coeffSizeBound b :=
    fun k a => ⟨(hHK X (coeffSizeBoundAux b + b) s (P k a) hX (hPSize2 k a)).1,
      (hHK X (coeffSizeBoundAux b + b) s (P k a) hX (hPSize2 k a)).2.1⟩
  let A : Matrix (Fin (b + 1) × (Fin s → Fin (coeffSizeBound b + 1))) (Option (Fin s) → Fin (fibreCountBound b + 1)) ℤ :=
    Matrix.of fun r a => (P r.1 a).coeff (Finsupp.equivFunOnFinite.symm fun i => ((r.2 i : ℕ)))
  have hrows : Fintype.card (Fin (b + 1) × (Fin s → Fin (coeffSizeBound b + 1))) =
      (b + 1) * (coeffSizeBound b + 1) ^ s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcols : Fintype.card (Option (Fin s) → Fin (fibreCountBound b + 1)) = (fibreCountBound b + 1) ^ (s + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have h2 := twice_coeff_count_le_fibre_count_pow (s := s) hsLeB3
  have hpos : 0 < (b + 1) * (coeffSizeBound b + 1) ^ s := by positivity
  obtain ⟨t, htNe, htKernel, htBound⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hrows, hcols]; omega) (by rw [hrows]; exact hpos)
  have hAn := (Matrix.norm_le_iff (A := A) (by positivity : (0 : ℝ) ≤ ((X ^ coeffSizeBound b : ℕ) : ℝ))).2
    fun r a => by
      simp only [A, Matrix.of_apply]
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hPc r.1 a).2 _
  have hRankApply := rpow_ratio_bound_le (by rw [hrows, hcols]; exact h2) (by rw [hrows]; exact hpos) hAn
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) htBound
  rw [hcols] at hRankApply
  have htAbs : ∀ a, (t a).natAbs ≤ (fibreCountBound b + 1) ^ (s + 1) * X ^ coeffSizeBound b := by
    intro a
    have h := (norm_le_pi_norm t a).trans hRankApply
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨ex, hExSpec⟩ : ∃ ex : (Option (Fin s) → Fin (fibreCountBound b + 1)) → (Option (Fin s) →₀ ℕ),
      ∀ a o, ex a o = a o := ⟨fun a => Finsupp.equivFunOnFinite.symm fun o => (a o : ℕ), fun a o => by simp⟩
  have hex : Function.Injective ex := by
    intro a a' h
    funext o
    have h' := congrArg (fun f : Option (Fin s) →₀ ℕ => f o) h
    simp only [hExSpec] at h'
    exact Fin.ext h'
  obtain ⟨P₀, hP0_2⟩ : ∃ P₀ : MvPolynomial (Option (Fin s)) ℤ, P₀ = ∑ a, monomial (ex a) (t a) := ⟨_, rfl⟩
  have hcoeff : ∀ a, P₀.coeff (ex a) = t a := by
    intro a
    rw [hP0_2, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      rw [if_neg fun h => ha' (hex h)]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsupp : ∀ m ∈ P₀.support, ∃ a, ex a = m := by
    intro m hm
    by_contra hno
    push_neg at hno
    apply mem_support_iff.1 hm
    rw [hP0_2, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun a _ => if_neg (hno a)
  have hP₀ : P₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 htNe
    intro h
    apply ha
    rw [← hcoeff a, h]
    simp
  have hExDegLe : ∀ a, ((ex a).sum fun _ e => e) ≤ (b + 1) * fibreCountBound b := by
    intro a
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [hExSpec]
    calc ∑ o, ((a o : ℕ)) ≤ ∑ _o : Option (Fin s), fibreCountBound b :=
          Finset.sum_le_sum fun o _ => Nat.lt_succ_iff.1 (a o).2
      _ = (s + 1) * fibreCountBound b := by simp
      _ ≤ (b + 1) * fibreCountBound b := Nat.mul_le_mul_right _ (by omega)
  have hDegP : P₀.totalDegree ≤ (b + 1) * fibreCountBound b := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, rfl⟩ := hsupp m hm
    exact hExDegLe a
  have hL1Le : coeffNatAbsSum5 P₀ ≤ ∑ a, (t a).natAbs := by
    unfold coeffNatAbsSum5
    calc ∑ m ∈ P₀.support, (P₀.coeff m).natAbs ≤ ∑ m ∈ Finset.univ.image ex, (P₀.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Nat.zero_le _
          obtain ⟨a, rfl⟩ := hsupp m hm
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      _ = ∑ a, (t a).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hex h]
          simp only [hcoeff]
  have hSmall : Small2 X (relationBound2 b) P₀ := by
    have h3 : 3 * (b + 1) * fibreCountBound b = (b + 1) * fibreCountBound b + 2 * ((b + 1) * fibreCountBound b) := by ring
    refine ⟨hDegP.trans (by unfold relationBound2; omega), ?_⟩
    have hFibLe : fibreCountBound b + 1 ≤ X ^ fibreCountBound b := succ_le_pow_of_two_le2 hX _
    have hcard : (fibreCountBound b + 1) ^ (s + 1) ≤ X ^ ((b + 1) * fibreCountBound b) := by
      calc (fibreCountBound b + 1) ^ (s + 1) ≤ (X ^ fibreCountBound b) ^ (s + 1) := Nat.pow_le_pow_left hFibLe _
        _ = X ^ ((s + 1) * fibreCountBound b) := by rw [← pow_mul, mul_comm]
        _ ≤ X ^ ((b + 1) * fibreCountBound b) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc coeffNatAbsSum5 P₀ ≤ ∑ a, (t a).natAbs := hL1Le
      _ ≤ ∑ _a : Option (Fin s) → Fin (fibreCountBound b + 1), (fibreCountBound b + 1) ^ (s + 1) * X ^ coeffSizeBound b :=
          Finset.sum_le_sum fun a _ => htAbs a
      _ = (fibreCountBound b + 1) ^ (s + 1) * ((fibreCountBound b + 1) ^ (s + 1) * X ^ coeffSizeBound b) := by
          rw [Finset.sum_const, Finset.card_univ, hcols, smul_eq_mul]
      _ ≤ X ^ ((b + 1) * fibreCountBound b) * (X ^ ((b + 1) * fibreCountBound b) * X ^ coeffSizeBound b) := by
          gcongr
      _ = X ^ (2 * ((b + 1) * fibreCountBound b) + coeffSizeBound b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ relationBound2 b := Nat.pow_le_pow_right (by omega) (by unfold relationBound2; omega)
  obtain ⟨y', hy'⟩ : ∃ y' : Option (Fin s) → (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯, ∀ o, ((y' o : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) : FunctionFieldAlgebraicClosure s) = y o :=
    ⟨fun o => ⟨y o, hyMem58 o⟩, fun o => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option (Fin s) → (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯, ∀ o, ((z' o : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) : FunctionFieldAlgebraicClosure s) = z o :=
    ⟨fun o => ⟨z o, hzMem46 o⟩, fun o => rfl⟩
  obtain ⟨θ, hθ, hThetaEq⟩ : ∃ θ : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯, θ = AdjoinSimple.gen (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s) ∧ (θ : FunctionFieldAlgebraicClosure s) = Θ :=
    ⟨_, rfl, AdjoinSimple.coe_gen _ _⟩
  have hwe : ∀ k a, (⟨_, hwK k a⟩ : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) = θ ^ (k : ℕ) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (fibreCountBound b - a o) := by
    intro k a
    apply Subtype.ext
    push_cast [hy', hz', hThetaEq]
    rfl
  have hSumZero : ∀ k : Fin (b + 1), ∑ a, t a • P k a = 0 := by
    intro k
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [show (0 : IntegerPolynomialRing s).coeff m = 0 by simp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∀ i, m i ≤ coeffSizeBound b
    · have hCoord := congrFun htKernel (k, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, Fin.val_mk,
        Finsupp.equivFunOnFinite_symm_coe] at hCoord
      rw [← hCoord]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · push_neg at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc : (P k a).coeff m = 0 := by
        by_contra hc
        have h1 := le_totalDegree (mem_support_iff.2 hc)
        have h2 := exponent_le_exponent_sum m i
        have h3 := (hPc k a).1
        omega
      rw [hc, mul_zero]
  have hTraceZero : ∀ k : Fin (b + 1), Algebra.trace (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯
      (θ ^ (k : ℕ) * ∑ a, (t a : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (fibreCountBound b - a o)) = 0 := by
    intro k
    rw [Finset.mul_sum]
    have hTermEq : ∀ a, θ ^ (k : ℕ) * ((t a : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (fibreCountBound b - a o)) =
        t a • (⟨_, hwK k a⟩ : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) := by
      intro a
      rw [hwe, zsmul_eq_mul]
      ring
    simp only [hTermEq, map_sum, map_zsmul, ← hTraceP]
    have h := congrArg (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s)) (hSumZero k)
    simp only [map_sum, map_zsmul, map_zero] at h
    exact h
  have hE : (∑ a, (t a : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (fibreCountBound b - a o)) = 0 := by
    have hTraceForm : Algebra.traceForm (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯
        (∑ a, (t a : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (fibreCountBound b - a o)) = 0 := by
      refine (adjoin.powerBasis hint).basis.ext fun i => ?_
      rw [PowerBasis.basis_eq_pow, adjoin.powerBasis_gen, Algebra.traceForm_apply, LinearMap.zero_apply, mul_comm,
        ← hθ]
      have hi : (i : ℕ) < b + 1 := by
        have h : (i : ℕ) < (adjoin.powerBasis hint).dim := i.2
        have h' := adjoin.powerBasis_dim hint
        omega
      exact hTraceZero ⟨i, hi⟩
    have hnd := traceForm_nondegenerate (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯
    have hz : ∀ n, Algebra.traceForm (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯
        (∑ a, (t a : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (fibreCountBound b - a o)) n = 0 :=
      fun n => by rw [hTraceForm]; rfl
    exact hnd.1 _ hz
  have hvMul : ∀ o, v o * z' o = y' o := fun o => Subtype.ext (by push_cast [hy', hz']; exact hyz o)
  have hzNe : ∀ o, z' o ≠ 0 := by
    intro o h
    apply hZNonneg3 o
    have h' : ((z' o : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) : FunctionFieldAlgebraicClosure s) = 0 := by rw [h]; rfl
    rw [hz'] at h'
    exact Subtype.ext h'
  have hrel : aeval v P₀ * ∏ o, z' o ^ fibreCountBound b =
      ∑ a, (t a : (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (fibreCountBound b - a o) := by
    rw [hP0_2, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [hExSpec, ← hvMul o, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)]
  have hProdNe : ∏ o, z' o ^ fibreCountBound b ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (hzNe o)
  exact ⟨P₀, hP₀, hSmall, (mul_eq_zero.1 (hrel.trans hE)).resolve_right hProdNe⟩

end sourceSiegel

end JacobianRelations

open JacobianRelations in
theorem exchange_relation_of_algebraic_inputs : NonzeroPartialRelationsOfGrowthBounds := by
  intro hIntegralSizeClosure _ hHK hMinpolyTraceNorm hParam
  refine ⟨partialsBound, fun G _ hG X b s Θ 𝒟 v j hX hsLeB3 hΘ hIndexWeightEq hWitness h1 h2 => ?_⟩
  obtain ⟨P₀, hP₀, hs, hPSpec⟩ := exists_small_relation hIntegralSizeClosure hHK hMinpolyTraceNorm v hX hsLeB3 hΘ hIndexWeightEq hWitness
  obtain ⟨P, hPs, hPBound, hn, hj⟩ := exists_small_relation_two_pderivs hParam 𝒟.D v j h1 h2 hX P₀ hP₀ hs hPSpec
  exact ⟨P, small_mono24 hX hPs (hG b), hPBound, hn, hj⟩

end ArithmeticCore.UniformSelection.PolyNorms
