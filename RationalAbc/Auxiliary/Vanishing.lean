import Mathlib.Algebra.BigOperators.Field
import RationalAbc.Auxiliary.Frames

/-!
# One polynomial for all three substitutions

Project 11, P.M42692. Choose the identity, the swap and the shear
as the three frames in the support theorem. The first two give lower
bounds on each slot weight. Their sum is fixed at N, so each lower
bound also gives an upper bound on the opposite slot.

For each frame, convert the support gap into a power of U₀ and then
apply the derivative estimate. The exponent of U₀ in each surviving
monomial gives the required vanishing order after division by pᵐ.
-/

open MvPolynomial hiding totalDegree
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Auxiliary

namespace Reindex

-- Project 11 · P.M81211 · lines 10–22
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {depthIn : κ → ℕ} {K : Type} [CommRing K]

-- Move a variable to another slot of the same depth, preserving its level.
def slotMap (φ : κ → ι) (h : ∀ k, depthIn k = dep (φ k)) (v : WittCoordIdx depthIn) : WittCoordIdx dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, depthIn k = dep (φ k))

omit [Fact p.Prime] in
theorem eval_reindexed : evalWitt K depthIn (fun k => wittVariables p dep K (φ k)) = rename (slotMap φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have hj : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [evalWitt_X, rename_X, wittVariables, WittVector.coeff_mk, dite_eq_left hj]
  rfl

-- Project 11 · P.M81211 · lines 33–41
omit [Fact p.Prime] in
theorem indexWeight_mapDomain (ω : ι → ℝ) (a : WittMultiIndex depthIn) :
    indexWeight p ω (Finsupp.mapDomain (slotMap φ h) a) = indexWeight p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, indexWeight, indexWeight, map_add, map_add]
    exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, indexWeight, indexWeight, Finsupp.weight_single, Finsupp.weight_single]
    simp only [slotMap, coordWeight, h]

end Reindex

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M28137 · lines 15–21
omit [Fact p.Prime] in
private theorem indexWeight_single (ω : ι → ℝ) (v : WittCoordIdx dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem indexWeight_zero (ω : ι → ℝ) : indexWeight p ω (0 : WittMultiIndex dep) = 0 := map_zero _

-- Project 11 · P.M28137 · lines 34–44
omit [Fact p.Prime] in
private theorem slotDegree_zero [DecidableEq ι] (l : ι) : slotDegree p (0 : WittMultiIndex dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem slotDegree_add [DecidableEq ι] (a b : WittMultiIndex dep) (l : ι) :
    slotDegree p (a + b) l = slotDegree p a l + slotDegree p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem slotDegree_single [DecidableEq ι] (v : WittCoordIdx dep) (k : ℕ) (l : ι) :
    slotDegree p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [slotDegree, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

-- Project 11 · P.M28137 · lines 51–51
theorem indexWeight_add {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    (ω : ι → ℝ) (a b : WittMultiIndex dep) :
    indexWeight p ω (a + b) = indexWeight p ω a + indexWeight p ω b := map_add _ _ _

-- Project 11 · P.M28137 · lines 59–72
-- Regroup the monomial weight by slots, allowing different depths.
theorem indexWeight_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ l, ω l * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight_zero, slotDegree_zero]
  | add a b ha hb =>
    rw [indexWeight_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [slotDegree_add]; push_cast; ring
  | single v k =>
    rw [indexWeight_single, Finset.sum_eq_single v.1.1]
    · rw [slotDegree_single, ite_eq_left rfl, coordWeight]; push_cast; ring
    · intro l _ hl
      rw [slotDegree_single, ite_eq_right hl.symm]; simp
    · simp

end Degrees

section Normalization
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

-- Project 11 · P.M34780 · lines 106–111
theorem indexWeight_one {d : ℕ} (I : WittMultiIndex (constantDepth d (m + 1))) :
    indexWeight p 1 I = (totalDegree p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, totalDegree, coordWeight, Finsupp.weight_apply, Finsupp.sum,
    Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

end Normalization

-- Project 11 · P.M42692 · lines 9–48
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem weight_split {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))} {N : ℕ}
    (hPN : P ∈ exactWeight p _ K 1 N) {a : WittMultiIndex (constantDepth 2 (m + 1))} (ha : a ∈ P.support) :
    (N : ℝ) = indexWeight p (indicatorWeight {0}) a + indexWeight p (indicatorWeight {1}) a := by
  rw [← mem_exactWeight_iff.1 hPN a ha]
  simp [indexWeight_eq_sum, indicatorWeight, Fin.sum_univ_two]

private theorem changeFrame_zero (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :
    changeFrame p K m (testFrame (WittVector p K) 0) P = P := by
  rw [changeFrame, show testFrame (WittVector p K) 0 = 1 from rfl, applyFrame_one, evalWitt_variables]

-- Swapping the two slots is a renaming of polynomial variables.
private theorem changeFrame_one (P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :
    changeFrame p K m (testFrame (WittVector p K) 1) P =
      rename (Reindex.slotMap (dep := constantDepth 2 (m + 1)) Fin.rev fun _ => rfl) P := by
  have huni : wittVariables p (constantDepth 2 (m + 1)) K =
      ![wittVariables p (constantDepth 2 (m + 1)) K 0, wittVariables p (constantDepth 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : applyFrame (testFrame (WittVector p K) 1) (wittVariables p (constantDepth 2 (m + 1)) K) =
      fun k => wittVariables p (constantDepth 2 (m + 1)) K (Fin.rev k) := by
    rw [huni, testFrame_pair]
    funext k; fin_cases k <;> rfl
  rw [changeFrame, hact, Reindex.eval_reindexed]

-- Injectivity ensures the renamed monomial still occurs in the support.
private theorem second_slot_of_swap {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))} {γ : ℝ}
    (hP : changeFrame p K m (testFrame (WittVector p K) 1) P ∈ weightAtLeast p _ K (indicatorWeight {0}) γ)
    {a : WittMultiIndex (constantDepth 2 (m + 1))} (ha : a ∈ P.support) :
    γ ≤ indexWeight p (indicatorWeight {1}) a := by
  have hinj :
      Function.Injective (Reindex.slotMap (dep := constantDepth 2 (m + 1)) Fin.rev fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : WittCoordIdx (constantDepth 2 (m + 1)) => x.1) hvw
    simp only [Reindex.slotMap, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.rev_injective h1.1) h1.2)
  rw [changeFrame_one] at hP
  have hmem := mem_weightAtLeast_iff.1 hP _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [Reindex.indexWeight_mapDomain] at hmem
  have hω : (fun k => indicatorWeight {(0 : Fin 2)} (Fin.rev k)) = indicatorWeight {1} := by
    funext k; fin_cases k <;> simp [indicatorWeight]
  rwa [hω] at hmem

-- Project 11 · P.M42692 · lines 50–74
-- Move a frame change from the polynomial to its evaluation point.
private theorem eval_changeFrame (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ)
    (Q : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :
    evalWitt K _ (powerPair p K m e) (changeFrame p K m B' Q) =
      evalWitt K _ (applyFrame B' (powerPair p K m e)) Q := by
  rw [changeFrame, map_evalWitt (evalWitt K _ (powerPair p K m e))]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  rw [mapFamily, map_applyFrame]
  exact truncate_applyFrame B' (fun i => truncate_eval_variables (powerPair p K m e) i) l

private theorem vanishingPoint_eq_frame (v : Fin 3) (e : ℕ) :
    vanishingPoint p K m v e = applyFrame (testFrame (WittVector p K) v) (powerPair p K m e) := by
  have hMapId : ∀ {ι : Type} (z : WittFamily p ι (WittCoordinatePolynomial K (constantDepth 3 (m + 1)))),
      mapFamily (RingHom.id _) z = z :=
    fun z => by funext l; simp [mapFamily, WittVector.map_id]
  have h := map_vanishingPoint (p := p) (K := K) (m := m) (RingHom.id _) v e
  rwa [hMapId, hMapId] at h

-- If Xᵍ divides Xᵏ R, every monomial in R contributes at least g − k copies of X.
private theorem exponent_lower_bound {σ : Type} {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (hdvd : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

-- Project 11 · P.M42692 · lines 76–102
theorem support_to_vanishing : VanishingFromSupport := by
  intro hSupport hDivisibility hDerivative p _ K _ _ m D i N T hT hm hi hBalance
  -- Choose all three frames at once, before fixing v or e.
  obtain ⟨P, hP0, hPN, hFrames⟩ :=
    hSupport p K m 3 D i N T (testFrame (WittVector p K)) (by norm_num) hT hm hi hBalance
  refine ⟨P, hP0, hPN,
    Fin.forall_fin_two.2 ⟨mem_weightAtMost_iff.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩,
    fun v e hpe => ?_⟩
  · linarith [weight_split hPN ha, second_slot_of_swap (hFrames 1).1 ha]
  · linarith [weight_split hPN ha,
      mem_weightAtLeast_iff.1 (hFrames 0).1 a (by rwa [changeFrame_zero])]
  · have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    -- Apply the divisibility and derivative estimates at this test point.
    have hDiv := hDivisibility p K m e _ _ hpe ((hFrames v).2 e he)
    rw [eval_changeFrame] at hDiv
    refine mem_vanishingConditions_iff.2 fun I b hb => ?_
    have hd := hDerivative p K m (inverseFrame (WittVector p K) v) (testFrame (WittVector p K) v) e _ P I
      (testFrame_mul_inverse _ v) hDiv
    rw [vanishingPoint_eq_frame] at hb
    have hle := (Nat.cast_le (α := ℝ)).2 (exponent_lower_bound hd hb)
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    -- At constant depth m + 1 the normalization factor is the same in both slots.
    have hNorm : indexWeight p 1 I = ((slotDegree p I 0 : ℝ) + slotDegree p I 1) / (p : ℝ) ^ m := by
      rw [indexWeight_one, ← sum_slotDegree, Nat.cast_add]
    rw [Set.mem_ofPred_eq]
    show ((e : ℝ) - 1) * D - (e + m + 1) * indexWeight p 1 I ≤ (b (vanishingCoord m) : ℝ) / (p : ℝ) ^ m
    -- Clear the denominator. The allowed loss has an extra copy of the nonnegative weight.
    rw [le_div_iff₀ hq, sub_mul, hNorm, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle
    nlinarith

end RationalAbcReading.Auxiliary
