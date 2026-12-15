/- Reading edition
Proves binomial-weighted house bounds for products and powers of polynomials, then builds
an integral slot matrix with bounded entries whose injectivity yields an integer control
matrix relating consecutive expansion stages.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.AuxiliaryBounds.F.FrobeniusScoreUnderIntegerMatrixMap
public import P.AuxiliaryBounds.S.SylvesterBlockVertexSubmodules
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.ZeroEstimates.I.IntegralBasisHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace HouseProductBounds
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

def BinomialHouseBound (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem house_one3 : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by rw [pow_zero]
    _ = 1 := by rw [house_pow, pow_zero]

theorem house_zero4 : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simpa using this

theorem span_bound_one (H : ℝ) : BinomialHouseBound H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [house_one3]
  · simp [coeff_one, house_zero4]

theorem binomial_house_bound_mul {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : BinomialHouseBound H a p) (hq : BinomialHouseBound H b q) :
    BinomialHouseBound H (a + b) (p * q) := by
  intro n
  rw [coeff_mul]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, house (p.coeff x.1 * q.coeff x.2)
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (H ^ a * (a.choose x.1 : ℝ)) * (H ^ b * (b.choose x.2 : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => (house_mul_le _ _).trans ?_
        exact mul_le_mul (hp _) (hq _) (house_nonneg _) (by positivity)
    _ = H ^ (a + b) * ((a + b).choose n : ℝ) := by
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum, pow_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        ring

theorem span_bound_pow {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : BinomialHouseBound H a p) : BinomialHouseBound H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using span_bound_one (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact binomial_house_bound_mul hH ih hp

theorem span_bound_prod {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, BinomialHouseBound H (a i) (f i)) : BinomialHouseBound H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using span_bound_one (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact binomial_house_bound_mul hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem span_bound_linearPoly {H : ℝ} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : BinomialHouseBound H 1 (ZeroEstimates.linearPoly x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [ZeroEstimates.linearPoly, coeff_C] using h2
  · simpa [ZeroEstimates.linearPoly, coeff_C, coeff_X] using h1
  · simp [ZeroEstimates.linearPoly, coeff_C, coeff_X, house_zero4, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem house_coeff_le_two_mul_pow {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : BinomialHouseBound H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section MatrixBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

def entryPair (E : h.ExpansionData k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.mappedLift v a 0, E.mappedLift v a 1)

def integralSlotMatrix (E : h.ExpansionData k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, ZeroEstimates.linearPoly (entryPair E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (ZeroEstimates.SlotMatrix.blockPoly s e (entryPair E) p).coeff r) c

theorem g_eq_algebra_map_mapped_lift (E : h.ExpansionData k) (v : Fin k) (a b : Fin 2) : E.g v a b = algebraMap (𝓞 L) L (E.mappedLift v a b) := by
  rw [E.cast v]
  rfl

theorem linearPoly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (ZeroEstimates.linearPoly x).map f = ZeroEstimates.linearPoly (f x.1, f x.2) := by
  simp [ZeroEstimates.linearPoly]

theorem coefficientSlot_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (ZeroEstimates.SlotMatrix.blockPoly s e q p).map f = ZeroEstimates.SlotMatrix.blockPoly s e (fun v a => (f (q v a).1, f (q v a).2)) p := by
  simp only [ZeroEstimates.SlotMatrix.blockPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, linearPoly_map]

theorem expansion_points_eq_cast (E : h.ExpansionData k) :
    ExpansionMatrix.SylvesterBlock.vertexRow E = fun v a => (algebraMap (𝓞 L) L (entryPair E v a).1, algebraMap (𝓞 L) L (entryPair E v a).2) := by
  funext v a
  simp only [ExpansionMatrix.SylvesterBlock.vertexRow, entryPair, g_eq_algebra_map_mapped_lift]

theorem integral_slot_matrix_cast_eq (E : h.ExpansionData k) (s : Fin k → ℕ) (e : ℕ) :
    toF (integralSlotMatrix E s e) = ExpansionMatrix.SylvesterBlock.sylvesterBlockMatrix E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, ZeroEstimates.linearPoly (entryPair E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (ExpansionMatrix.SylvesterBlock.jointLinearProduct E s * X ^ (j : ℕ)).coeff r
    rw [← Polynomial.coeff_map, ExpansionMatrix.SylvesterBlock.productPoly_eq_prod, expansion_points_eq_cast]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, linearPoly_map, Polynomial.map_X]
  · show algebraMap (𝓞 L) L ((ZeroEstimates.SlotMatrix.blockPoly s e (entryPair E) p).coeff r) =
      (ZeroEstimates.SlotMatrix.blockPoly s e (ExpansionMatrix.SylvesterBlock.vertexRow E) p).coeff r
    rw [← Polynomial.coeff_map, coefficientSlot_map, expansion_points_eq_cast]

theorem house_slot_entry_le (E : h.ExpansionData k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (ExpansionMatrix.SylvesterBlock.sylvesterBlockMatrix E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have hHNonneg : (0 : ℝ) ≤ E.H := Nat.cast_nonneg _
  have hOneLeTwiceH : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have hVAProperty : ∀ v a, BinomialHouseBound (E.H : ℝ) 1 (ZeroEstimates.linearPoly (ExpansionMatrix.SylvesterBlock.vertexRow E v a)) := by
    intro v a
    refine span_bound_linearPoly ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [g_eq_algebra_map_mapped_lift]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [g_eq_algebra_map_mapped_lift]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((ExpansionMatrix.SylvesterBlock.jointLinearProduct E s * X ^ (j : ℕ)).coeff r) ≤ _
    have hπ : BinomialHouseBound (E.H : ℝ) (∑ v, s v) (ExpansionMatrix.SylvesterBlock.jointLinearProduct E s) := by
      rw [ExpansionMatrix.SylvesterBlock.productPoly_eq_prod]
      have := span_bound_prod hHNonneg Finset.univ (fun v => s v * 1)
        (fun v => ZeroEstimates.linearPoly (ExpansionMatrix.SylvesterBlock.vertexRow E v 0) ^ s v) (fun v _ => span_bound_pow hHNonneg (s v) (hVAProperty v 0))
      simpa using this
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (house_coeff_le_two_mul_pow hHNonneg hπ _).trans (pow_le_pow_right₀ hOneLeTwiceH (by omega))
    · rw [house_zero4]
      positivity
  · show house ((ZeroEstimates.SlotMatrix.blockPoly s e (ExpansionMatrix.SylvesterBlock.vertexRow E) p).coeff r) ≤ _
    have hc := binomial_house_bound_mul hHNonneg (binomial_house_bound_mul hHNonneg (span_bound_pow hHNonneg (p.2 : ℕ) (hVAProperty p.1 0))
      (span_bound_pow hHNonneg (ZeroEstimates.SlotMatrix.slotExponent2 s e p.1 - p.2) (hVAProperty p.1 1)))
      (span_bound_prod hHNonneg (Finset.univ.erase p.1) (fun u => 3 * s u * 1)
        (fun u => ZeroEstimates.linearPoly (ExpansionMatrix.SylvesterBlock.vertexRow E u 0) ^ (3 * s u)) fun u _ => span_bound_pow hHNonneg _ (hVAProperty u 0))
    simp only [mul_one] at hc
    rw [ZeroEstimates.SlotMatrix.slot_exponent_sum_eq he p] at hc
    exact house_coeff_le_two_mul_pow hHNonneg hc _

theorem slot_matrix_mulVec_injective (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (integralSlotMatrix E s e).mulVec := by
  intro x y hxy
  have hd : (integralSlotMatrix E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hL : (ExpansionMatrix.SylvesterBlock.sylvesterBlockMatrix E s e).mulVec (fun i => algebraMap (𝓞 L) L ((x - y) i)) = 0 := by
    rw [← integral_slot_matrix_cast_eq]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (integralSlotMatrix E s e) (x - y) r
    rw [hd] at this
    simpa [toF, Function.comp_def] using this.symm
  have h0 := ExpansionMatrix.SylvesterBlock.eq_zero_of_mulVec_eq_zero4 E h₀ he hL
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simpa using this)

end MatrixBounds

end HouseProductBounds

namespace ExpansionMatrix
open HouseProductBounds NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem exists_integer_control_matrix : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.ExpansionData k), E.IsAdapted (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.StepSandwich E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ coeffMatrix14 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (reg2 h.ω coeffMatrix14).mulVec ∧
        entriesBoundedBy (intMatrixCast ℚ (reg2 h.ω coeffMatrix14)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((jointVertexSub E s n e).blockSum (LocalModels.productSub fun p : (Σ v, Fin (s v)) =>
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF coeffMatrix14) =
          jointVertexSub E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, hBasisBound⟩ := exists_basis_coord_le_mul_house h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨integralSlotMatrix E s e, reg_mulVec_injective h.ω (slot_matrix_mulVec_injective E h₀ he), ?_, ?_⟩
  · intro p q
    show |(((h.ω.repr (integralSlotMatrix E s e p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast]
    refine (hBasisBound _ _).trans ?_
    have hg : house ((integralSlotMatrix E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (integral_slot_matrix_cast_eq E s e) p.1) q.1
      simp only [toF, Matrix.map_apply] at this
      have hx : ((integralSlotMatrix E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (integralSlotMatrix E s e p.1 q.1) := rfl
      rw [hx, this]
      exact house_slot_entry_le E he p.1 q.1
    have hw : house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
      Finset.single_le_sum (f := fun d => house ((h.ω d : 𝓞 L) : L)) (fun d _ => house_nonneg _)
        (Finset.mem_univ q.2)
    have hm : house (((integralSlotMatrix E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S := by
      have hmul : (((integralSlotMatrix E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) =
          ((integralSlotMatrix E s e p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by push_cast; rfl
      rw [hmul]
      exact (house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((integralSlotMatrix E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left hm hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast; ring
  · rw [integral_slot_matrix_cast_eq]
    have hCastIndexEq : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := fun p => by
      push_cast
      ring
    simp only [hCastIndexEq]
    exact ExpansionMatrix.SylvesterBlock.map_sylvesterBlock_blockSum E h₀ hW n he

end ExpansionMatrix

namespace IntegralControl

alias exists_integer_control_matrix := ExpansionMatrix.exists_integer_control_matrix

end IntegralControl
end ZeroEstimates.Field
