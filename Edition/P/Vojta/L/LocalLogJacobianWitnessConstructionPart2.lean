/- Reading edition
Proves `assemble_log_jacobian_witness : LogJacobianWitnessAssembly`. The `ProductFormulaProperties`, `GermBasicProperties`, `PerturbationStabilityStatement` and step inputs are assumed, not proved.
The germ is assumed to satisfy `Admissible4`, with the stated bounds on `t`, `b` and `w`.
Private lemmas bound place norms, choose a coordinate shift, and keep determinants in `weightedSimplex`.
In one case the witness comes from the assumed step input. In the other, coordinates are shifted by `1` on a subset so that `jacobianDet4` is unchanged while the logarithmic norm bound holds for `logJacobianDet`.
Warning: `hJacNe2` and `hJacMem2` refer to `logJacobianDet` in the first case and to `jacobianDet4` in the second.
Warning: the section `TranscendenceBasisAlgSize` contains only `weightedSimplex` closure lemmas. It states no transcendence basis or algebraic-size result.
Warning: `locally_realizable_of_weight_le` proves transfer of `Admissible4`. No realizability predicate appears in its statement.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module Height ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open Fintype (card)

namespace LogJacobianWitnessAssembly

section Norms
variable (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
include hL

private theorem one_le_place_bound (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1

private theorem log_place_bound_nonneg (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (one_le_place_bound hL w N)

private theorem log_place_bound_mul (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (one_le_place_bound hL w N)).ne'
    (zero_lt_one.trans_le (one_le_place_bound hL w M)).ne']

private theorem log_place_bound_pow (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := log_place_bound_mul hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, log_place_bound_mul hL w, ih]
    push_cast
    ring

private theorem bound_le_of_dvd {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_place_bound hL w N)) (one_le_place_bound hL w _)

private theorem log_transfer_cost_bound_mono (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (transferCost N S)) ≤ Real.log (w.bound (transferCost N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_place_bound hL w _)) (bound_le_of_dvd hL w ?_)
  simp only [transferCost, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [factorialPNat, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)

private theorem norm_prod2 {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem place_norm_pos_of_ne_zero {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)

private theorem nonunit_penalty_le_log_norm {ι : Type} (x : ι → F) : nonUnitLogNorm w x ≤ w.logNorm2 := by
  unfold nonUnitLogNorm
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1

end Norms

private theorem finite_place_one_add_eq_one {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)

private theorem exists_subset_shift_log_norm_le (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        nonUnitLogNorm w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := log_place_bound_nonneg hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have hUnitVal : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact finite_place_one_add_eq_one v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [hUnitVal i]; exact one_pos), ?_⟩
    have hch : nonUnitLogNorm (Sum.inr v : IndexSet F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold nonUnitLogNorm
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (hUnitVal i)))]
    have hsum :
        ∑ i, Real.log (IndexSet.norm (Sum.inr v : IndexSet F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show IndexSet.norm (Sum.inr v : IndexSet F) _ = v _ from rfl, hUnitVal i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (place_norm_pos_of_ne_zero hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : nonUnitLogNorm w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold nonUnitLogNorm
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (nonunit_penalty_le_log_norm hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith

private theorem log_jacobian_mul_prod_eq_jacobian {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    logJacobianDet D u * ∏ i, u i = jacobianDet4 D u := by
  have hj : jacobianDet4 D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [jacobianDet4, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', logJacobianDet, mul_comm]

private theorem thousand_mul_endpoint_weight_le (a k : ℕ) : 1000 * endpointCutWeight a k ≤ endpointCutWeight a (k + 1) := by
  rw [endpointCutWeight_succ]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem locally_realizable_of_weight_le {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.Admissible4 a X L k) (hStage : a ≤ L') (hle : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' :=
  ⟨h.1, hStage, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (small_mono10 (by have := h.2.2.1; omega) le_rfl (size_mono10 hle) hs)⟩

section TranscendenceBasisAlgSize
variable (hR : GermBasicProperties) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR

private theorem weighted_simplex_mono_level {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.weightedSimplex 2 L₁ f) :
    𝒢.weightedSimplex 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf

private theorem weighted_simplex_derivation (hRealizable : 𝒢.Admissible4 a 2 L 3) {f : 𝒢.K} (hf : 𝒢.weightedSimplex 2 L f)
    (k : Fin 𝒢.s) : 𝒢.weightedSimplex 2 (L + endpointCutWeight a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.locallyRealizable_mono_k (by norm_num) hRealizable) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i

private theorem weighted_simplex_mul (hsa : 𝒢.s ≤ a) (ha : 0 < a) (hStage : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.weightedSimplex 2 L f) (hg : 𝒢.weightedSimplex 2 L g) : 𝒢.weightedSimplex 2 (L + endpointCutWeight a 1) (f * g) :=
  weightedSimplex_mul 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha hStage le_rfl hf hg

omit hR in
private theorem weighted_simplex_det (hPerturbationStability : PerturbationStabilityStatement) (hRealizable : 𝒢.Admissible4 a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.weightedSimplex 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1) (M i j)) :
    𝒢.weightedSimplex 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2) M.det := by
  have c2 : 1000 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := thousand_mul_endpoint_weight_le a 2
  have c1 : 1000 * endpointCutWeight a 1 ≤ endpointCutWeight a 2 := thousand_mul_endpoint_weight_le a 1
  have hStage := hRealizable.2.1
  have h := hPerturbationStability F 𝒢 a 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1) (locally_realizable_of_weight_le hRealizable (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using hRealizable.1) hM).1

private theorem weighted_simplex_log_jacobian (hPerturbationStability : PerturbationStabilityStatement) (hRealizable : 𝒢.Admissible4 a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.weightedSimplex 2 L (u i)) :
    𝒢.weightedSimplex 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2) (logJacobianDet 𝒢.D u) := by
  have hc := endpointCutWeight_pos a 2
  have hStage := hRealizable.2.1
  have h := weighted_simplex_det 𝒢 hPerturbationStability hRealizable (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.locallyRealizable_mono_k (by norm_num) hRealizable) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact weighted_simplex_mul hR 𝒢 hRealizable.1 ha (by omega) (weighted_simplex_derivation hR 𝒢 hRealizable (hu i) k)
      (weighted_simplex_mono_level hR 𝒢 (by omega) hinv)
  exact h

private theorem weighted_simplex_jacobian (hPerturbationStability : PerturbationStabilityStatement) (hRealizable : 𝒢.Admissible4 a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.weightedSimplex 2 L (u i)) :
    𝒢.weightedSimplex 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2) (jacobianDet4 𝒢.D u) := by
  have h := weighted_simplex_det 𝒢 hPerturbationStability hRealizable (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    weighted_simplex_mono_level hR 𝒢 (by omega) (weighted_simplex_derivation hR 𝒢 hRealizable (hu i) k)
  exact h

end TranscendenceBasisAlgSize

end LogJacobianWitnessAssembly

open LogJacobianWitnessAssembly in
theorem assemble_log_jacobian_witness : LogJacobianWitnessAssembly := by
  intro hPL hR hPerturbationStability hStep F _ _ 𝒢 a L s t b w N hRealizable ht hb hbBound
  dsimp only
  unfold Germ.HasLocalLogJacobianWitness
  have hsa : 𝒢.s ≤ a := hRealizable.1
  have hStage : a ≤ L := hRealizable.2.1
  have c1 : 1000 * endpointCutWeight a 1 ≤ endpointCutWeight a 2 := thousand_mul_endpoint_weight_le a 1
  have c2 : 1000 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := thousand_mul_endpoint_weight_le a 2
  have hWeight3to4 : 1000 * endpointCutWeight a 3 ≤ endpointCutWeight a 4 := thousand_mul_endpoint_weight_le a 3
  have hWeight4to5 : 1000 * endpointCutWeight a 4 ≤ endpointCutWeight a 5 := thousand_mul_endpoint_weight_le a 4
  have c0 := endpointCutWeight_pos a 1
  have hc0 : endpointCutWeight a 0 = 1 := by simp [endpointCutWeight]
  have hLocalZero : 𝒢.Admissible4 a 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2 + endpointCutWeight a 1) 0 :=
    locally_realizable_of_weight_le hRealizable (by omega) (by omega)
  have hStageMono := log_transfer_cost_bound_mono hPL w N (size_mono10
    (show L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 4 ≤ L + endpointCutWeight a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * transferCost N (size (L + endpointCutWeight a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (transferCost N (size (L + endpointCutWeight a 5)))) := by
    rw [log_place_bound_mul hPL w, log_place_bound_pow hPL w]
    push_cast
    ring
  have hB := log_place_bound_nonneg hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := one_le_place_bound hPL w
    (transferCost N (size (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 4)))
  have htT : ∀ j, 𝒢.weightedSimplex 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2 + endpointCutWeight a 1) (t j) :=
    fun j => weighted_simplex_mono_level hR 𝒢 (by omega) (ht j)
  have hbMem : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have hPLw := (hPL F).1 w
  have hNormZero : w.norm 0 = 0 := ((hPLw 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ hCardLeA hSimplex hMainStep => ?_, fun hCardLeA hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at hCardLeA
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact hCardLeA
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.weightedSimplex 2 (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2 + endpointCutWeight a 1)
        (b * logJacobianDet 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      weighted_simplex_mul hR 𝒢 hsa ha (by omega) (weighted_simplex_mono_level hR 𝒢 (by omega) hb)
        (weighted_simplex_log_jacobian hR 𝒢 hPerturbationStability hRealizable ha fun i => hSimplex _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := hStep F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * logJacobianDet 𝒢.D fun i => (j i : 𝒢.K)) hLocalZero hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := hMainStep O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N hbBound
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have hJacMem2 : logJacobianDet 𝒢.D u ∈ 𝒢.z.A := (weighted_simplex_log_jacobian hR 𝒢 hPerturbationStability hRealizable ha fun i => hSimplex _ (j i).2).1
    have hJacNe2 : logJacobianDet 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [mem_and_val_mul 𝒢.z hbMem hJacMem2, (hPLw _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (logJacobianDet 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have hNormPos : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (hPLw _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hJNonzero : 0 < w.norm (𝒢.z.val (logJacobianDet 𝒢.D u)) := lt_of_le_of_ne (hPLw _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have hLogBound := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul hNormPos.ne' hJNonzero.ne']
      at hLogBound
    refine ⟨u, fun i => (j i).2, hJacNe2, ?_⟩
    have hch := nonunit_penalty_le_log_norm hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at hCardLeA
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using hCardLeA
    obtain ⟨I, hI0, hI⟩ := hStep F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * jacobianDet4 𝒢.D (t ∘ I)) hLocalZero hcard htT
      (fun I => weighted_simplex_mul hR 𝒢 hsa ha (by omega) (weighted_simplex_mono_level hR 𝒢 (by omega) hb)
        (weighted_simplex_jacobian hR 𝒢 hPerturbationStability hRealizable fun i => ht (I i))) hO w N hbBound
    set J := jacobianDet4 𝒢.D (t ∘ I) with hIndexJ
    have hJacMem2 : J ∈ 𝒢.z.A := (weighted_simplex_jacobian hR 𝒢 hPerturbationStability hRealizable fun i => ht (I i)).1
    have hJacNe2 : J ≠ 0 := right_ne_zero_of_mul hI0
    have htNe : ∀ i, t (I i) ≠ 0 := fun i h0 => hJacNe2 (by
      rw [hIndexJ, jacobianDet4]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [mem_and_val_mul 𝒢.z hbMem hJacMem2, (hPLw _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have hNormPos : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (hPLw _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hJNonzero : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (hPLw _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have hLogBound := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul hNormPos.ne' hJNonzero.ne']
      at hLogBound
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, hNormZero] at hJNonzero; exact lt_irrefl _ hJNonzero
    have hCompMem4 : logJacobianDet 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (weighted_simplex_log_jacobian hR 𝒢 hPerturbationStability hRealizable ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have hValFactor : 𝒢.z.val J = 𝒢.z.val (logJacobianDet 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [hIndexJ, ← log_jacobian_mul_prod_eq_jacobian 𝒢.D (t ∘ I) htNe,
          mem_and_val_mul 𝒢.z hCompMem4 (prod_mem_and_val_prod2 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (prod_mem_and_val_prod2 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [hValFactor] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, hShift⟩ := exists_subset_shift_log_norm_le hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => hbBound (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have huMem : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have hValComp : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [mem_and_val_add 𝒢.z 𝒢.z.A.one_mem (htA _), val_one2]
      · rfl
    have huValNe : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun hValComp i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => huValNe i (by rw [h0, val_zero2])
    have hDetEq : jacobianDet4 𝒢.D u = J := by
      rw [hIndexJ, jacobianDet4, jacobianDet4]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have hProdEq : logJacobianDet 𝒢.D u * ∏ i, u i = J := (log_jacobian_mul_prod_eq_jacobian 𝒢.D u hu0).trans hDetEq
    have hProdNe : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have hDetMem : logJacobianDet 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq hProdNe hProdEq, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem hJacMem2 (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (huMem i) (huValNe i))
    have hDetNe : logJacobianDet 𝒢.D u ≠ 0 := fun h0 => hJacNe2 (by rw [← hProdEq, h0, zero_mul])
    have hValEq : 𝒢.z.val J = 𝒢.z.val (logJacobianDet 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← hProdEq, mem_and_val_mul 𝒢.z hDetMem (prod_mem_and_val_prod2 𝒢.z Finset.univ _ fun i _ => huMem i).1,
        (prod_mem_and_val_prod2 𝒢.z Finset.univ _ fun i _ => huMem i).2]
    have hDetValNe : 𝒢.z.val (logJacobianDet 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [hValEq, h, zero_mul])
    have hLogEq : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (logJacobianDet 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [hValEq, (hPLw _ _).1, norm_prod2 hPL w, Real.log_mul (place_norm_pos_of_ne_zero hPL w hDetValNe).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (place_norm_pos_of_ne_zero hPL w (huValNe i)).ne'),
        Real.log_prod fun i _ => (place_norm_pos_of_ne_zero hPL w (huValNe i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), hValComp]
    refine ⟨u, fun i => ?_, hDetNe, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [hValComp, hN']
      linarith

end ArithmeticCore.V.AtlasAssembly
