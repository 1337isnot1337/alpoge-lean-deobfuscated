/- Reading edition
Combines weighted span laws for sums, products, and powers with polynomial degree
estimates and zeroth coefficient specialization to control Witt evaluations of period
polynomials.
-/

import P.Arithmetic.W.WittSpanBoundsAndInverseIdentities
import P.Vojta.W.WittFiltrationAndScaledRootExpansions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily)
open ArithmeticCore.V.Vojta (Bounded2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)
open ArithmeticCore.NumberFields

namespace Construction26

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

theorem weighted_span_bound_mono4 (hL : PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℝ} {a : WittVector p S}
    (h : PeriodRepresentation.WittWeightBound p K n x c a)
    (hc : c ≤ c') : PeriodRepresentation.WittWeightBound p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

theorem weighted_span_bound_nat_mono2 (hL : PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℕ} {a : WittVector p S}
    (h : PeriodRepresentation.WittWeightBound p K n x c a)
    (hc : c ≤ c') : PeriodRepresentation.WittWeightBound p K n x c' a :=
  weighted_span_bound_mono4 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
theorem weighted_span_bound_zero (c : ℝ) : PeriodRepresentation.WittWeightBound p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem weighted_span_bound_map_algebra_map (w : WittVector p K) (c : ℕ) :
    PeriodRepresentation.WittWeightBound p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine PeriodRepresentation.eval_space_monotone p K n x ?_ (PeriodRepresentation.algebraMap_mem_filtration p K n x _)
  positivity

theorem weighted_span_bound_generator2 (hL : PeriodRepresentation.weightedSpanLawsStatement) (l : η) : PeriodRepresentation.WittWeightBound p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

theorem weighted_span_bound_int_cast2 (hL : PeriodRepresentation.weightedSpanLawsStatement) (c : ℕ) (m : ℤ) :
    PeriodRepresentation.WittWeightBound p K n x c (m : WittVector p S) :=
  weighted_span_bound_mono4 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

theorem weighted_span_bound_add2 (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {a b : WittVector p S}
    (ha : PeriodRepresentation.WittWeightBound p K n x c a)
    (hb : PeriodRepresentation.WittWeightBound p K n x c b) : PeriodRepresentation.WittWeightBound p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

theorem weighted_span_bound_mul2 (hL : PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℕ} {a b : WittVector p S}
    (ha : PeriodRepresentation.WittWeightBound p K n x c a)
    (hb : PeriodRepresentation.WittWeightBound p K n x c' b) : PeriodRepresentation.WittWeightBound p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

theorem weighted_span_bound_pow2 (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {a : WittVector p S}
    (ha : PeriodRepresentation.WittWeightBound p K n x c a) (m : ℕ) :
    PeriodRepresentation.WittWeightBound p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using weighted_span_bound_int_cast2 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact weighted_span_bound_mul2 hL ih ha

theorem weighted_span_bound_sum2 (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, PeriodRepresentation.WittWeightBound p K n x c (f i)) : PeriodRepresentation.WittWeightBound p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_span_bound_zero (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weighted_span_bound_add2 hL (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weighted_span_bound_prod_const (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, PeriodRepresentation.WittWeightBound p K n x c (f i)) :
        PeriodRepresentation.WittWeightBound p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_span_bound_int_cast2 hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine weighted_span_bound_nat_mono2 hL (weighted_span_bound_mul2 hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem witt_span_bound_int_poly_eval (hL : PeriodRepresentation.weightedSpanLawsStatement) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (hWitness : ∀ i, PeriodRepresentation.WittWeightBound p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    PeriodRepresentation.WittWeightBound p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine weighted_span_bound_sum2 hL _ _ fun d hd => ?_
  have hProdEq31 : ∀ s : Finset α,
      PeriodRepresentation.WittWeightBound p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using weighted_span_bound_int_cast2 hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact weighted_span_bound_nat_mono2 hL (weighted_span_bound_mul2 hL (weighted_span_bound_pow2 hL (hWitness i) (d i)) ih) (le_of_eq (by ring))
  have hDegSumLe : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine weighted_span_bound_nat_mono2 hL (weighted_span_bound_mul2 hL (weighted_span_bound_int_cast2 hL 0 (f.coeff d)) (hProdEq31 d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T hDegSumLe

theorem weighted_span_bound_eval_params_vars (hL : PeriodRepresentation.weightedSpanLawsStatement) {α β : Type} (c : α → WittVector p S)
    (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, PeriodRepresentation.WittWeightBound p K n x T (c i)) (hz : ∀ i, PeriodRepresentation.WittWeightBound p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) :
        PeriodRepresentation.WittWeightBound p K n x ((g * T : ℕ) : ℝ) (evalParamsVars c z f) :=
  witt_span_bound_int_poly_eval hL (Sum.elim c z) (fun i => by
      cases i with | inl i => exact hc i | inr i => exact hz i) f hf

omit [Fact p.Prime] [CharP K p] in
theorem coeff_zero_mem (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : PeriodRepresentation.WittWeightBound p K n x c a) :
    a.coeff 0 ∈ PeriodRepresentation.evalSpace p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0

omit [CharP K p] in
theorem aeval_mem {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ v, f v ∈ PeriodRepresentation.evalSpace p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) :
        aeval f P ∈ PeriodRepresentation.evalSpace p K n x (D * q) := by
  refine PeriodRepresentation.sum_mem_filtration p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr

end Laws

theorem eval_params_vars_coeff_zero {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R]
    (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (evalParamsVars c z f).coeff 0 = evalParamsVars (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (evalParamsVars c z) =
      evalParamsVars (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [evalParamsVars]) fun i => by cases i <;> simp [evalParamsVars]
  exact DFunLike.congr_fun h f

theorem auxiliary_bounds_le_eighth_power {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤
        (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have hDegreeBoundM : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), hDegreeBoundM.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega)
        (Nat.add_le_add (hDegreeBoundM.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _
        (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)

end Construction26

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ]

open Construction26 in
theorem period_encoding_witt_span_bound (hL : PeriodRepresentation.weightedSpanLawsStatement) (𝒜 : IsBasis2 γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, QuotientRepresentation (𝒜.embedInterval j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.Size2 g)
    (hb : ∀ j, Bounded2 g (den j) ∧ Bounded2 g (cof j) ∧ ∀ l, Bounded2 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → ResidueClosureWittVectors p) (c : γ → ResidueClosureWittVectors p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
    (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : evalWittPolynomial p (PrimeFieldClosure p) X
        (specialize c' (∏ j, rename (boundaryIndexEmbed j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (rightInv2 u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ evalParamsVars cS t 𝒜.D * rightInv2 = 1 ∧
      u * (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) rightInv2 ∧
          PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (evalParamsVars cS t 𝒜.D) ∧
      (∀ j f, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (evalParamsVars cS t (𝒜.β j f))) ∧
      (∀ j f i, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (evalParamsVars cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (evalParamsVars cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hqDef
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with hBDef4
  obtain ⟨optionValues, hOptionValuesEq⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o =
      WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨boundaryValues, hBoundaryValuesEq⟩ : ∃ f : μ → GridBoundary ι φ → WittVector p S, ∀ j w, f j w =
      X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, boundaryValues j (.inl none) = X (.inl none) := fun j => by rw [hBoundaryValuesEq]; rfl
  have hxs : ∀ j l, boundaryValues j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [hBoundaryValuesEq]; rfl
  have hDenSome : ∀ a, optionValues (some a) = optionValues none * cS a := fun a => by rw [hOptionValuesEq, hOptionValuesEq, hc a, map_mul]
  have hProdEq31 : (∏ j, evalParamsVars optionValues (boundaryValues j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [ArithmeticCore.V.QuotientAndDeterminantSizeBounds.periodWeightedCopyConstruction.eval_witt_polynomial_specialize, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [evalParamsVars, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [hOptionValuesEq, hBoundaryValuesEq, boundaryIndexEmbed]
  obtain ⟨auxInv, hAuxInv⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, evalParamsVars optionValues (boundaryValues j') (den j') := ⟨_, fun _ => rfl⟩
  have hEvalMulAux : ∀ j, evalParamsVars optionValues (boundaryValues j) (den j) * auxInv j = 1 := fun j => by
    rw [hAuxInv]
    refine Eq.trans ?_ hProdEq31
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (evalParamsVars optionValues (boundaryValues j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (hEvalMulAux j).symm⟩
  obtain ⟨someIndex⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP someIndex) (WittVector p S) optionValues (boundaryValues someIndex)).1 (hdu someIndex)
  rw [hx0] at hxu
  obtain ⟨xInv, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, hTEq⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * xInv :=
      ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by
    rw [hTEq, mul_left_comm, hix, mul_one]
  have hEvalAtIndex : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j,
      evalCoeffPoly c t 0 (𝒜.embedInterval j).W = 0 := by
    intros; simp [IsBasis2.embedInterval, evalCoeffPoly]
  have hBoundaryEval : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : GridBoundary ι φ → R)
      (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (evalParamsVars c' x (den j)) → IsUnit (evalParamsVars c t 𝒜.D) ∧ ∀ f,
          IsUnit (evalParamsVars c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (hEvalAtIndex R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [IsBasis2.embedInterval, evalCoeffPoly] using h1.2.2.2.1 f
  have hxj : ∀ j l, boundaryValues j (.inl (some l)) = boundaryValues j (.inl none) * t l := fun j l => by
    rw [hxs, hx0]; exact ht l
  have hEvalUnit : IsUnit (evalParamsVars cS t 𝒜.D) := (hBoundaryEval someIndex _ optionValues cS (boundaryValues someIndex) t hDenSome (hxj someIndex) (hdu someIndex)).1
  obtain ⟨rightInv2, hRightInv⟩ := hEvalUnit.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (optionValues none).coeff 0 = 0
    rw [hOptionValuesEq, WittVector.map_coeff, h0, map_zero]
  obtain ⟨coeffInv, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have hNoneMulMapEqOne : optionValues none * WittVector.map (algebraMap (PrimeFieldClosure p) S) coeffInv = 1 := by
    rw [hOptionValuesEq, ← map_mul, hic, map_one]
  have hVarBound : ∀ v, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (X v) := fun v => weighted_span_bound_generator2 hL (some v)
  have hEBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) E := weighted_span_bound_generator2 hL none
  have hAuxBound : ∀ j, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (B : ℝ) (auxInv j) := fun j => by
    rw [hAuxInv]
    have hf : ∀ j' ∈ Finset.univ.erase j,
        PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((g * 1 : ℕ) : ℝ) (evalParamsVars optionValues (boundaryValues j') (den j')) :=
      fun j' _ => weighted_span_bound_eval_params_vars hL optionValues (boundaryValues j') (fun o => by rw [hOptionValuesEq]; exact weighted_span_bound_map_algebra_map _ 1)
        (fun w => by rw [hBoundaryValuesEq]; exact hVarBound _) (den j') (hb j').1.1
    refine weighted_span_bound_nat_mono2 hL (weighted_span_bound_mul2 hL hEBound (weighted_span_bound_prod_const hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), Bounded2 g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : GridBoundary ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (evalParamsVars c' x (den j)) → IsUnit (evalParamsVars c t P)) →
      xInv.coeff 0 ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (evalParamsVars cS t P).coeff 0 * b = 1 := by
    intro j P hPb hPProp
    obtain ⟨v, w, m, hWitness, hw, hm, hS⟩ := bounded_inverse_unit_identities (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) hPProp (fun o => (c' o).coeff 0)
          (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨constCoeffs, hxb⟩ : ∃ f : GridBoundary ι φ → S, ∀ w, f w = (boundaryValues j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : evalParamsVars (fun o => algebraMap (PrimeFieldClosure p) S ((c' o).coeff 0)) constCoeffs (den j) *
        (auxInv j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (hEvalMulAux j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, eval_params_vars_coeff_zero] at h1
      have hDenCoeffZero : (fun i => (optionValues i).coeff 0) = fun o => algebraMap (PrimeFieldClosure p) S ((c' o).coeff 0) :=
        funext fun o => by rw [hOptionValuesEq, WittVector.map_coeff]
      have hCoordCoeffZero : (fun i => (boundaryValues j i).coeff 0) = constCoeffs := funext fun w => (hxb w).symm
      rw [hDenCoeffZero, hCoordCoeffZero] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S constCoeffs ((auxInv j).coeff 0) hden
    have hConstMulInv : constCoeffs (.inl none) * xInv.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : xInv.coeff 0 = aeval constCoeffs v * (auxInv j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (hConstMulInv.trans h0.symm)
    have hConstMemFilt : ∀ w, constCoeffs w ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, hBoundaryValuesEq]; exact coeff_zero_mem hn (hVarBound _)
    have hOneQNonneg : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have hCoeffZeroMem : (auxInv j).coeff 0 ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y ((B : ℝ) * q) :=
        coeff_zero_mem hn (hAuxBound j)
    have hEvalV := aeval_mem constCoeffs hOneQNonneg hConstMemFilt v hWitness
    constructor
    · rw [heq]
      refine PeriodRepresentation.eval_space_monotone p (PrimeFieldClosure p) n y (le_of_eq ?_)
          (PeriodRepresentation.mul_mem_filtration p (PrimeFieldClosure p) n y hEvalV hCoeffZeroMem)
      push_cast; ring
    · refine ⟨aeval constCoeffs w * (auxInv j).coeff 0 ^ m, ?_, ?_⟩
      · have hEvalW := aeval_mem constCoeffs hOneQNonneg hConstMemFilt w hw
        have hem := PeriodRepresentation.pow_mem_evaluated_filtration p (PrimeFieldClosure p) n y hCoeffZeroMem m
        refine PeriodRepresentation.eval_space_monotone p (PrimeFieldClosure p) n y ?_ (PeriodRepresentation.mul_mem_filtration p (PrimeFieldClosure p) n y hEvalW hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have hBQNonneg : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' hBQNonneg
        push_cast at this ⊢
        nlinarith
      · have hTCoeffZero : (fun l => (t l).coeff 0) = fun l =>
            constCoeffs (.inl (some l)) * (aeval constCoeffs v * (auxInv j).coeff 0) := by
          funext l
          rw [hTEq, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have hCSCoeffZero : (fun i => (cS i).coeff 0) = fun a => algebraMap (PrimeFieldClosure p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [eval_params_vars_coeff_zero, hTCoeffZero, hCSCoeffZero]
        exact h1
  obtain ⟨hKeyUnit, -⟩ := key someIndex 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (hBoundaryEval someIndex R c' c x t hc hx h).1
  have hInvBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) xInv :=
    witt_span_bound_inverse hL y (c := 1) (c₀ := g + B) (hVarBound (.inl none))
        (by rw [mul_div_assoc]; exact hKeyUnit) hix
  have htS : ∀ l, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [hTEq]; exact weighted_span_bound_mul2 hL (hVarBound _) hInvBound
  have hPolyEvalBound : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (evalParamsVars cS t P) :=
          fun P hP =>
    weighted_span_bound_eval_params_vars hL cS t (fun a => weighted_span_bound_map_algebra_map (c a) _) htS P hP
  obtain ⟨-, hKeySpec, hKeyAux, hKeyConclusion⟩ := key someIndex 𝒜.D hsize.1 fun R _ c' c x t hc hx h =>
      (hBoundaryEval someIndex R c' c x t hc hx h).1
  have hInvCoeffZero : rightInv2.coeff 0 = hKeySpec := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hRightInv
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hKeyConclusion) (h2.trans hKeyConclusion.symm)
  have hScaledInput := witt_span_bound_inverse hL y (c := g * (1 + n * (1 + (g + B))))
      (c₀ := (g + 2) ^ 3 * (1 + B))
    (hPolyEvalBound 𝒜.D hsize.1.1) (by rw [mul_div_assoc, hInvCoeffZero]; exact hKeyAux) hRightInv
  have hBoundAtN := auxiliary_bounds_le_eighth_power hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [hqDef, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, rightInv2, (WittVector.map (algebraMap (PrimeFieldClosure p) S) coeffInv * xInv) ^ g, ht, hRightInv, ?_, fun l => ?_,
      ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (PrimeFieldClosure p) S) coeffInv * xInv * (optionValues none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (PrimeFieldClosure p) S) coeffInv * xInv * (optionValues none * X (.inl none)) =
        (optionValues none * WittVector.map (algebraMap (PrimeFieldClosure p) S) coeffInv) * (X (.inl none) * xInv) by
          ring, hNoneMulMapEqOne, hix, one_mul]
    rw [← mul_pow, ← hOptionValuesEq, h3, one_pow]
  · exact weighted_span_bound_nat_mono2 hL (htS l) hBoundAtN.1
  · exact weighted_span_bound_nat_mono2 hL hScaledInput hBoundAtN.2.2.1
  · refine weighted_span_bound_nat_mono2 hL (weighted_span_bound_pow2 hL (weighted_span_bound_mul2 hL (weighted_span_bound_map_algebra_map coeffInv 0) hInvBound) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans hBoundAtN.2.1
  · exact weighted_span_bound_nat_mono2 hL (hPolyEvalBound 𝒜.D hsize.1.1) hBoundAtN.2.1
  · exact weighted_span_bound_nat_mono2 hL (hPolyEvalBound _ (hsize.2.2.1 j f).1) hBoundAtN.2.1
  · exact weighted_span_bound_nat_mono2 hL (hPolyEvalBound _ (hsize.2.1 j f i).1) hBoundAtN.2.1
  · obtain ⟨-, b, hbBound, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (hBoundaryEval j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine PeriodRepresentation.eval_space_monotone p (PrimeFieldClosure p) n y ?_ (PeriodRepresentation.pow_mem_evaluated_filtration p (PrimeFieldClosure p) n y hbBound (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 hBoundAtN.2.2.2

end ArithmeticCore.FixedDegree2
