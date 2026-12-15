/- Reading edition
Performs induction on weight height for Lie algebra root data, bounds weights and
denominators, and shows suitable factorial units yield structural conditions and integral
matched transition matrices.
-/

import P.PureShimura.M.MonomialRepresentativesOfWeylElements
import P.PureShimura.B.BoundedWordLengthsInChevalleyGroups
import P.SpecialPoints.I.IntegerSizeBoundsForLieData

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2 PureShimura2.L PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open SecondAuxIndex (AdmissibleRing WittMultiIndex IntLatticeAut)
variable {n N l l₀ R t d e k : ℕ} {H : WeightedLieData N l} {H₀ : WeightedLieData n l₀} {x y : ℤ}

section
variable (σ : Std H)
include σ
theorem exists_power_series_correction {i} (a : 0 ≤ H.wt i) (z : H.wt i ≠ 0) : ∃ k b s j, H.wt b = Pi.single k 1 ∧ H.L.c i b s ≠ 0 ∧ H.wt j + H.wt s = 0 ∧
    H.wt i = H.wt j + H.wt b ∧ 0 ≤ H.wt j := by
  obtain ⟨_, _, ν, cr⟩ := σ.exists_sl2_data z
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
    by_contra! f
    have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
    rw [cr.two] at this; omega
  have hNuPos : 0 < ν k := pos_of_mul_pos_right hk (a k)
  have hWtPos : 0 < H.wt i k := pos_of_mul_pos_left hk hNuPos.le
  obtain ⟨b, hb⟩ := σ.base.1 k
  obtain ⟨s, hs⟩ := SecondAuxIndex.dropUnit cr (a := b) (by rw [hb]; simpa using hNuPos)
  obtain ⟨j, e⟩ := SecondAuxIndex.of_equiv2 σ s
  have e2 : H.wt i = H.wt j + H.wt b := by rw [H.inducedMap _ _ _ hs, eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨k, b, s, j, hb, hs, (add_comm _ _).trans e, e2, fun u => ?_⟩
  have := congrFun e2 u
  have := a u
  by_cases f : u = k <;> simp_all
theorem induction_on_weight_height {p : ℕ → Fin N → Prop} (h0 : ∀ i, H.wt i = 0 → p 0 i) (h : ∀ (M : ℕ) i k b s j, H.wt b = Pi.single k 1 → H.L.c i b s ≠ 0 →
    H.wt j + H.wt s = 0 → H.wt i = H.wt j + H.wt b → H.wt i ⬝ᵥ 1 = M + 1 → p M j → p (M + 1) i) (M : ℕ) :
    ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 = M → p M i := by
  induction M with
  | zero => exact fun i a c => h0 i (by_contra fun z => (SecondAuxIndex.dotProduct_one_pos a z).ne' c)
  | succ M ih =>
    intro i a c
    obtain ⟨k, b, s, j, p1, p2, hStep16, hIndexEq20, hCorrection⟩ := exists_power_series_correction σ a fun z => by simp [z] at c; omega
    exact h M i k b s j p1 p2 hStep16 hIndexEq20 c (ih j hCorrection (by rw [hIndexEq20, add_dotProduct, p1] at c; simpa using c))
theorem height_bound3 (i) : (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := by
  have p : ∀ i, 0 ≤ H.wt i → (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := fun i a => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    have := induction_on_weight_height σ (p := fun M _ => Finset.range (M + 1) ⊆ Finset.univ.image fun j => (H.wt j ⬝ᵥ 1).natAbs)
      (fun i z => by simpa using ⟨i, by simp [z]⟩) (fun M i _ _ _ _ _ _ _ _ c ih => by
        rw [Finset.range_add_one]; exact Finset.insert_subset (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩) ih) M i a c
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    refine ⟨by omega, fun k => ?_⟩
    have q : H.wt i k * 1 ≤ H.wt i ⬝ᵥ 1 := Finset.single_le_sum (f := fun k => H.wt i k * 1) (fun k _ => by simpa using a k) (Finset.mem_univ k)
    have : 0 ≤ H.wt i k := a k
    omega
  refine (σ.base.2 i).elim (p i) fun a => ?_
  obtain ⟨j, e⟩ := SecondAuxIndex.of_equiv2 σ i
  simpa [eq_neg_of_add_eq_zero_right e] using p j (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 a)
theorem exists_eq_single_of_sum_one {i} (c : H.wt i ⬝ᵥ 1 = 1) : ∃ k, H.wt i = Pi.single k 1 := by
  have a := (σ.base.2 i).resolve_right fun a => (c ▸ one_pos : 0 < H.wt i ⬝ᵥ 1).not_ge (Finset.sum_nonpos fun k _ => by simpa using a k)
  obtain ⟨k, b, s, j, p1, -, -, hIndexEq20, hCorrection⟩ := exists_power_series_correction σ a fun z => by simp [z] at c
  rw [hIndexEq20, add_dotProduct, p1] at c
  exact ⟨k, by rw [hIndexEq20, p1, show H.wt j = 0 from by_contra fun z => (SecondAuxIndex.dotProduct_one_pos hCorrection z).ne' (by simpa using c), zero_add]⟩
theorem rank_le_dim : l ≤ N := σ.rank ▸ (Finset.card_filter_le _ _).trans (by simp)
theorem Sc.wt (s : Sc R H.L) (i k) : AbsLePow R 1 (H.wt i k) := by have := (height_bound3 σ i).2 k; have := s.1; rw [AbsLePow, pow_one]; omega
end
section
variable (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem killingDet_add_three_le : (killingMatrix2 H.L ℤ).det.natAbs + 3 ≤ AuxiliaryBounds R 3 := by
  have := (bounded_det4 h s.1 s.killingMatrix2).slotDegree (k := 2) h (by nlinarith)
  have : 99 * AuxiliaryBounds R 2 ≤ AuxiliaryBounds R 3 := mul_fieldConstruction_le_succ h
  have := exponent_le_slotDegree (k := 2) h
  omega
omit σ in
theorem natAbs_le_fieldConstruction {i j m ν} (c : LocalPowers H i j m ν) : m.natAbs ≤ AuxiliaryBounds R 3 := c.mEq ▸ (s.monoElt h _ _ _ _).slotDegree h ((by omega : 4 ≤ R).trans (Nat.le_self_pow (by omega) R))
theorem structure_of_factorial_unit {c : ℕ} (e : AuxiliaryBounds R 3 ≤ c) (A : Type) [CommRing A] (u : IsUnit (c.factorial : A)) : IsGoodRing H A ∧ AdmissibleRing H A ∧ ControlAssignment H A := by
  have γ := σ.hRelation3 ((killingDet_add_three_le σ s h).trans e) u
  have ln := (rank_le_dim σ).trans s.1
  have k : ∀ {d z}, AbsLePow R d z → d ≤ R ^ 2 → z ≠ 0 → IsUnit (z : A) := fun a b z => det_unit_and_eq_inv_mul_vec u z ((a.slotDegree h b).trans ((fieldConstruction_mono h (by omega)).trans e))
  obtain ⟨μ, hμ⟩ := target2 h ln 2
  refine ⟨⟨γ, σ, fun d => det_unit_and_eq_inv_mul_vec u d.ne ((natAbs_le_fieldConstruction s h d).trans e), μ, fun a b f => ?_⟩, ⟨γ, σ, fun i j a b => ?_,
    fun a b j => k ((s.wt σ a j).sub2 h (s.wt σ b j)) (by nlinarith), fun i a b => k (s.c i a b) (by nlinarith)⟩, fun f a b j =>
      k (((s.wt σ a j).le h).sub2 h (bounded_sum22 (by simpa using ln) fun i => (s.wt σ b i).mul (s.wt σ (f i) j))) (by nlinarith)⟩
  · obtain ⟨p, q⟩ := hμ (H.wt a - H.wt b) fun j => (s.wt σ a j).sub2 h (s.wt σ b j)
    rw [← sub_dotProduct]
    exact k q (by nlinarith) (mt p (sub_ne_zero.2 f))
  · obtain ⟨m, ν, d⟩ := σ.coordStepRel_spec a b
    exact ⟨m, ν, d, det_unit_and_eq_inv_mul_vec u d.ne ((natAbs_le_fieldConstruction s h d).trans e)⟩
end

variable (H H₀) in
structure IntertwiningCompatibility (r : Fin N → Fin n) {K : Type} [Field K] (Q : Matrix (Fin N) (Fin n) K) : Prop where
  hRelation3 : AdmissibleRing H K
  hm : ∀ x, Q * ad H₀.L K x = ad H.L K (Q *ᵥ x) * Q
  mem_roots_map_of_eval_eq_zero : ∀ i, H.wt i ≠ 0 → H₀.wt (r i) ≠ 0 ∧ Q i (r i) ≠ 0 ∧ (∀ a, a ≠ i → Q a (r i) = 0) ∧ ∀ j, j ≠ r i → Q i j = 0
  hPrimeCase : ∀ a j, H.wt a = 0 → H₀.wt j ≠ 0 → Q a j = 0
  norm2 : ∀ i k, H.wt i = Pi.single k 1 → Q i (r i) = 1
section
variable {r : Fin N → Fin n} {K : Type} [Field K] {Q : Matrix (Fin N) (Fin n) K} (q : IntertwiningCompatibility H H₀ r Q) {i j : Fin N}
include q
theorem IntertwiningCompatibility.partitionEntropy {A : SquareMatrix n K} {B : SquareMatrix N K} (e : Q * A = B * Q) (a : H.wt i ≠ 0) (b : H.wt j ≠ 0) : Q i (r i) * A (r i) (r j) = B i j * Q j (r j) := by
  have := congrFun₂ e i (r j)
  rwa [mul_apply, mul_apply, Finset.sum_eq_single_of_mem (r i) (Finset.mem_univ _) fun c _ f => by rw [(q.mem_roots_map_of_eval_eq_zero i a).2.2.2 c f, zero_mul],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun c _ f => by rw [(q.mem_roots_map_of_eval_eq_zero j b).2.2.1 c f, mul_zero]] at this
theorem IntertwiningCompatibility.E (a : H.wt i ≠ 0) : Q * (H₀.L.c (r i)).map (Int.cast : ℤ → K) = Q i (r i) • (H.L.c i).map (Int.cast : ℤ → K) * Q := by
  rw [← coeff_operator_eigen_eq, ← coeff_operator_eigen_eq, q.hm, ← ad_smul]
  exact congrArg (ad H.L K · * Q) (funext fun c => by by_cases f : c = i <;> simp [f, (q.mem_roots_map_of_eval_eq_zero i a).2.2.1 c])
theorem IntertwiningCompatibility.bracket_bounded (a : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) : K) ≠ 0 ∧
    ((H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)) (r i) (r i) : ℤ) =
      Q i (r i) * Q j (r j) * ((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) := by
  obtain ⟨m, ν, c, u⟩ := q.hRelation3.coordStepRel_spec i j a e
  have := q.partitionEntropy (A := (Int.castRingHom K).mapMatrix (H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)))
    (B := (Q i (r i) * Q j (r j)) • (Int.castRingHom K).mapMatrix (H.L.c i * H.L.c j - H.L.c j * H.L.c i)) (by
      simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.mul_sub, ← Matrix.mul_assoc, q.E a, q.E c.wt_ne_zero_right]
      simp only [Matrix.mul_assoc, q.E a, q.E c.wt_ne_zero_right, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul]
      module) a a
  exact ⟨c.mEq ▸ u.ne_zero, mul_left_cancel₀ (q.mem_roots_map_of_eval_eq_zero i a).2.1 (this.trans (mul_comm _ _))⟩
end
variable (H H₀) in
def Frame2 (r : Fin N → Fin n) (t d : ℕ) (a : Fin N) (j : Fin n) : Prop := ∃ u v : ℤ, AbsLePow t d u ∧ AbsLePow t d v ∧
  ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), IntertwiningCompatibility H H₀ r Q → (v : K) ≠ 0 ∧ v * Q a j = u
theorem frameMatrix_bound (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) (a j) : Frame2 H H₀ r R (R ^ 2) a j := by
  have z : ∀ {d a j}, (∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), IntertwiningCompatibility H H₀ r Q → Q a j = 0) → Frame2 H H₀ r R d a j := fun f =>
    ⟨0, 1, bounded_zero6, bounded_one7 h, fun K _ Q q => by simp [f K Q q]⟩
  have p : ∀ i, 0 ≤ H.wt i → H.wt i ≠ 0 → Frame2 H H₀ r R (5 * R) i (r i) := fun i a b => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    obtain ⟨u, v, f1, f2, hCombined3⟩ := induction_on_weight_height σ (p := fun M i => H.wt i ≠ 0 → Frame2 H H₀ r R (5 * M) i (r i)) (fun i z f => (f z).elim)
      (fun M i k b s' j p1 p2 hStep16 hIndexEq20 _ ih i0 => by
        by_cases hShiftEq14 : H.wt j = 0
        · exact ⟨1, 1, bounded_one7 h, bounded_one7 h, fun K _ Q q => by simp [q.norm2 i k (by rw [hIndexEq20, hShiftEq14, zero_add, p1])]⟩
        obtain ⟨u, v, f1, f2, hCombined3⟩ := ih hShiftEq14
        refine ⟨_, _, (f1.mul (s.monoElt h j s' j j)).mul (s₀.c (r i) (r b) (r s')), (f2.mul (s₀.monoElt h (r j) (r s') (r j) (r j))).mul (s.c i b s'),
          fun K _ Q q => ?_⟩
        obtain ⟨g1, g2⟩ := hCombined3 K Q q
        obtain ⟨hComp10, hConstraintEq⟩ := q.bracket_bounded hShiftEq14 hStep16
        have hQMem := q.partitionEntropy (q.E i0) (i := b) (by simp [p1]) (SecondAuxIndex.wt_ne_zero_of_add_eq_zero hStep16 hShiftEq14)
        rw [q.norm2 b k p1, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, one_mul] at hQMem
        simp only [Int.cast_mul, hConstraintEq, hQMem, ← g2]
        exact ⟨mul_ne_zero (mul_ne_zero g1 (mul_ne_zero (mul_ne_zero (q.mem_roots_map_of_eval_eq_zero j hShiftEq14).2.1 (q.mem_roots_map_of_eval_eq_zero _ (SecondAuxIndex.wt_ne_zero_of_add_eq_zero hStep16 hShiftEq14)).2.1) hComp10))
          (q.hRelation3.str _ _ _ p2).ne_zero, by ring⟩) M i a c b
    have := (height_bound3 σ i).1
    have := s.1
    exact ⟨u, v, f1.le h, f2.le h, hCombined3⟩
  have hRSq : 5 * R + 4 ≤ R ^ 2 := by nlinarith
  by_cases a0 : H.wt a = 0
  · by_cases hShiftEq14 : H₀.wt j = 0
    swap
    · exact z fun K _ Q q => q.hPrimeCase a j a0 hShiftEq14
    refine ⟨cramer (killingMatrix2 H.L ℤ) (fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) a, (killingMatrix2 H.L ℤ).det,
      (bounded_det4 (d := 4) h s.1 fun b c => ?_).le h, (bounded_det4 h s.1 s.killingMatrix2).le h, fun K _ Q q => ⟨killing_det_cast (H := H) (R := K) ▸ q.hRelation3.killingMatrix2.ne_zero, ?_⟩⟩
    · rw [updateCol_apply]
      split_ifs
      exacts [(bounded_sum22 (by simpa using s.1) fun i => (s.c b i i).mul (e := 1) (by split_ifs; exacts [bounded_zero6, s₀.c _ _ _])).le h, s.killingMatrix2 b c]
    have c : Q *ᵥ Pi.single j 1 ∈ supportedOn2 H K {0} := fun i f => by simpa using (q.mem_roots_map_of_eval_eq_zero i f).2.2.2 j fun g => (q.mem_roots_map_of_eval_eq_zero i f).1 (g ▸ hShiftEq14)
    obtain ⟨t, e⟩ := σ.ad_weight_zero_eq_diagonal c
    have e2 : ∀ i, (((if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i) : ℤ)) : K) = degree4 H t i i := fun i => by
      split_ifs with f
      · simp [degree4, f]
      · have := q.partitionEntropy (q.hm (Pi.single j 1)) f f
        rw [coeff_operator_eigen_eq, e, mul_comm] at this
        exact mul_right_cancel₀ (q.mem_roots_map_of_eval_eq_zero i f).2.1 this
    have hCramer := congrArg ((Int.castRingHom K) ∘ ·) (mulVec_cramer (killingMatrix2 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i))
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 q.hRelation3.killingMatrix2) (a₁ := ((killingMatrix2 H.L ℤ).det : K) • Q *ᵥ Pi.single j 1)
      (a₂ := (Int.castRingHom K) ∘ cramer (killingMatrix2 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) (funext fun b => by
        rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct b (killingMatrix2 H.L K *ᵥ Q *ᵥ _), killing_eq_trace_ad_mul, e, coeff_operator_eigen_eq]
        refine Eq.trans ?_ ((congrFun hCramer b).symm.trans ((Int.castRingHom K).map_mulVec _ _ b))
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eq_intCast, e2]
        simp [degree4, trace])
    simpa using congrFun this a
  by_cases f : j = r a
  swap
  · exact z fun K _ Q q => (q.mem_roots_map_of_eval_eq_zero a a0).2.2.2 j f
  subst f
  rcases σ.base.2 a with b | b
  · exact let ⟨u, v, f1, f2, hCombined3⟩ := p a b a0; ⟨u, v, f1.le h, f2.le h, hCombined3⟩
  obtain ⟨i, e⟩ := SecondAuxIndex.of_equiv2 σ a
  have i0 := SecondAuxIndex.wt_ne_zero_of_add_eq_zero e a0
  obtain ⟨u, v, f1, f2, hCombined3⟩ := p i (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 b) i0
  refine ⟨_, _, (f2.mul (s₀.monoElt h (r a) (r i) (r a) (r a))).le h, (f1.mul (s.monoElt h a i a a)).le h, fun K _ Q q => ?_⟩
  obtain ⟨g1, g2⟩ := hCombined3 K Q q
  obtain ⟨hComp10, hConstraintEq⟩ := q.bracket_bounded a0 e
  simp only [Int.cast_mul, hConstraintEq, ← g2]
  exact ⟨mul_ne_zero (mul_ne_zero g1 (q.mem_roots_map_of_eval_eq_zero i i0).2.1) hComp10, by ring⟩
theorem den (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) : ∃ (D : ℤ) (δ : Matrix (Fin N) (Fin n) ℤ),
    AbsLePow R (R ^ 5) D ∧ (∀ a j, AbsLePow R (R ^ 5) (δ a j)) ∧ ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), IntertwiningCompatibility H H₀ r Q →
      (D : K) ≠ 0 ∧ δ.map (Int.cast : ℤ → K) = (D : K) • Q := by
  choose u v f1 f2 hCombined3 using fun p : Fin N × Fin n => frameMatrix_bound σ s s₀ h r p.1 p.2
  have c : ∀ T : Finset (Fin N × Fin n), R ^ 2 + R ^ 2 * T.card ≤ R ^ 5 := fun T => by
    have a : T.card ≤ R * R := T.card_le_univ.trans (by simpa using Nat.mul_le_mul s.1 s₀.1)
    rw [← mul_one_add, pow_add R 2 3]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h h])
  refine ⟨∏ p, v p, of fun a j => u (a, j) * ∏ p ∈ Finset.univ.erase (a, j), v p, (bounded_prod21 f2).le h (le_of_add_le_right (c _)),
    fun a j => ((f1 _).mul (bounded_prod21 f2)).le h (c _), fun K _ Q q =>
      ⟨by rw [Int.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun p _ => (hCombined3 p K Q q).1, Matrix.ext fun a j => ?_⟩⟩
  rw [map_apply, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, j)), Int.cast_mul, Int.cast_mul, ← (hCombined3 (a, j) K Q q).2]
  exact mul_right_comm _ _ _
section
variable {K : Type} [Field K] {w : IntLatticeAut l} {g g' : SquareMatrix N K} (σ : Std H) (ht : ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1) (s : MatchedBasic H w g g')
include σ ht s
theorem matched_symm : MatchedBasic H w.symm g' g := ⟨mul_eq_one_comm.1 s.inv, s.hm.inv2 s.inv, s.mon.inv2 s.inv, fun a b k p q => by
  have e : H.wt b = w (H.wt a) := by rw [q, w.apply_symm_apply]
  obtain ⟨k', f⟩ := exists_eq_single_of_sum_one σ (i := a) (by rw [← ht, ← e, p]; simp)
  have := congrFun₂ (show g' * g = 1 from mul_eq_one_comm.1 s.inv) a a
  rwa [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ u => by rw [s.mon.mapVector (by simp [f]) e c u, mul_zero],
    s.norm2 b a k' f e, mul_one, one_apply_eq] at this⟩
theorem plane_norm_of_weight_perm (δ : AdmissibleRing H K) {r} (e : ∀ a, H.wt a = w (H.wt (r a))) : IntertwiningCompatibility H H r g := ⟨δ, s.hm, fun i a =>
    have z : H.wt (r i) ≠ 0 := fun z => a (by rw [e, z, map_zero])
    ⟨z, let ⟨b, f⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one s.inv (r i); not_not.1 (mt (s.mon.mapVector z (e i) b) f) ▸ f, s.mon.mapVector z (e i), fun j f => s.mon i j fun u =>
      f (H.one _ _ (w.injective ((e i).symm.trans u)) z).symm⟩,
  fun a j p q => s.mon a j fun u => q (w.map_eq_zero_iff.1 (u.symm.trans p)), fun i k p =>
    let ⟨k', f⟩ := exists_eq_single_of_sum_one σ (i := r i) (by rw [← ht, ← e, p]; simp); s.norm2 i _ k' f (e i)⟩
end
theorem exists_integral_matched_pair (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : IntLatticeAut l} (d : IsAdmissibleWeightPerm H w) (c : ℕ) (e : AuxiliaryBounds R 6 ≤ c) : ∃ δ δ' : SquareMatrix N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : SquareMatrix N k, MatchedBasic H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → MatchedBasic H w (smulIntCast r δ) (smulIntCast r δ') := by
  choose r hr using d.2.1
  choose r' hr' using d.1
  obtain ⟨D, δ, a1, a2, a3⟩ := den σ s s h r
  obtain ⟨D', δ', b1, b2, first_index_card_le_two_pow_T⟩ := den σ s s h r'
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (structure_of_factorial_unit σ s h ((fieldConstruction_mono h (by omega)).trans e) k u).2.1
  obtain ⟨c1, c2⟩ := a3 k g (plane_norm_of_weight_perm σ d.2.2 q γ fun a => by rw [hr, w.apply_symm_apply])
  obtain ⟨finiteBranch, slotLabels⟩ := first_index_card_le_two_pow_T k g' (plane_norm_of_weight_perm σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (matched_symm σ d.2.2 q) γ fun a => by
    rw [hr', w.symm_apply_apply])
  have hRSixth : 2 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, AbsLePow R (2 * R ^ 5 + 8) x → AbsLePow R (2 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (det_unit_and_eq_inv_mul_vec u o (((a.sub2 h b).slotDegree h hRSixth).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, AbsLePow R (R ^ 5) D → (D : k) ≠ 0 → ∀ δ : SquareMatrix N ℤ, ∃ y : A, y * D = 1 ∧ smulIntCast x (((c.factorial : ℤ) / D) • δ) = smulIntCast y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.slotDegree h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [smulIntCast, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, hYSpec, y2⟩ := i D a1 c1 δ
  obtain ⟨y', hCubeAux, deltaFourthValue⟩ := i D' b1 finiteBranch δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ slotLabels
  rw [y2, deltaFourthValue]
  refine ⟨Matrix.ext fun a b => ?_, homogeneous_trans fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((bounded_matrix_mul_entry2 s.1 a2 b2 a b).le h) (((a1.mul b1).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [bounded_one7 h, bounded_zero6])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [smulIntCast, smulIntCast, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, hYSpec, hCubeAux, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (bounded_matrix_mul_entry2 s.1 a2 (s.c j) a b)).le h) ((bounded_matrix_mul_entry2 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => bounded_sum22 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [coeff_operator_eigen_eq] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [coeff_operator_eigen_eq]
    simp only [smulIntCast, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, hYSpec, one_mul]
  · simp [smulIntCast, z ((a2 a b).le h) bounded_zero6 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [smulIntCast, z ((a2 a b).le h) (a1.le h) (by rw [en, q.norm2 a b j p f, mul_one])] using hYSpec
theorem exists_short_word2 {M ι : Type} [Monoid M] [Fintype ι] {S : Set M} (f : M → ι) (i : Set.InjOn f (Submonoid.closure S)) {x}
    (m : x ∈ Submonoid.closure S) : ∃ L : List M, L.length ≤ Fintype.card ι ∧ (∀ y ∈ L, y ∈ S) ∧ L.prod = x := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure m
  induction e : L.length using Nat.strong_induction_on generalizing L with | _ n ih =>
  subst e
  by_cases! c : L.length ≤ Fintype.card ι
  · exact ⟨L, c, a, rfl⟩
  have t : ∀ j, (L.take j).prod ∈ Submonoid.closure S := fun j => list_prod_mem fun y u => Submonoid.subset_closure (a y (List.mem_of_mem_take u))
  obtain ⟨p, q, lt, e⟩ : ∃ p q : Fin L.length, p < q ∧ f (L.take p).prod = f (L.take q).prod := by
    obtain ⟨p, q, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin L.length => f (L.take j).prod) (by simpa using c)
    exact ne.lt_or_gt.elim (fun u => ⟨p, q, u, e⟩) fun u => ⟨q, p, u, e.symm⟩
  have e' : (L.take p ++ L.drop q).prod = L.prod := by rw [List.prod_append, i (t p) (t q) e, List.prod_take_mul_prod_drop]
  exact e' ▸ ih _ (by have := q.2; have : p.1 < q.1 := lt; simp; omega) _
    (fun y u => a y ((List.mem_append.1 u).elim List.mem_of_mem_take List.mem_of_mem_drop)) (e'.symm ▸ m) rfl
open SecondAuxIndex in
theorem closure_generation_bound (σ : Std H) (Λ : AuxVar2 l) (A : Type) [CommRing A] (B : Subring A) (γ : AdmissibleRing H B) : ∀ g ∈ weylRepresentativeSet H Λ B,
    HasBoundedRootWord H B (IsAdmissibleRoot H B {i | H.wt i ∈ Λ}) (3 * (N + 1) ^ N) g := fun g ⟨a, w, b, ω, c, d⟩ => by
  classical
  obtain ⟨L, l1, hLSpec, rfl⟩ := exists_short_word2 (ι := Fin N → Option (Fin N)) (fun ω j => if u : ω (H.wt j) ∈ Set.range H.wt then some u.choose else none)
    (fun ω p ω' q e => LinearMap.pi_ext fun k z => by
      obtain ⟨j, f⟩ := σ.base.1 k
      have p' := (σ.weyl_preserves_weights_and_lattice p).1 _ ⟨j, rfl⟩
      have q' := (σ.weyl_preserves_weights_and_lattice q).1 _ ⟨j, rfl⟩
      have := congrFun e j
      simp only [dif_pos p', dif_pos q', Option.some.injEq] at this
      rw [← mul_one z, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, ← f, ← p'.choose_spec, ← q'.choose_spec, this]) c
  have k : ∀ L : List (IntLatticeEnd l), (∀ y ∈ L, y ∈ liftedSum H (· ∈ Λ)) → ∃ (g : SquareMatrix N A) (w : IntLatticeAut l), WittMultiIndex H w g ∧ (∀ v, w v = L.prod v) ∧
      HasBoundedRootWord H B (IsAdmissibleRoot H B {i | H.wt i ∈ Λ}) (3 * L.length) g := fun L u => by
    induction L with
    | nil => exact ⟨1, _, torus_weight_preserving (one_mem (T H B)), fun _ => rfl, .tor (one_mem _)⟩
    | cons y L ih =>
      obtain ⟨g', w', b1, b2, first_index_card_le_two_pow_T⟩ := ih fun y v => u y (List.mem_cons_of_mem _ v)
      obtain ⟨i, j, m, ν, c, h, rfl⟩ := u y List.mem_cons_self
      obtain ⟨m', _, c', u⟩ := γ.coordStepRel_spec i j c.coroot2 c.of_equiv2
      obtain ⟨b, p, q⟩ := γ.exists_weyl_rep_sl2 c (by rwa [c.mEq, ← c'.mEq])
      have r : IsAdmissibleRoot H B {i | H.wt i ∈ Λ} i 1 := ⟨c.coroot2, h, one_mem _⟩
      have r' : IsAdmissibleRoot H B {i | H.wt i ∈ Λ} j b := ⟨c.wt_ne_zero_right, mem_of_add_eq_zero c.of_equiv2 h, p⟩
      exact ⟨_, _, q.mul b1, fun v => by rw [AddEquiv.trans_apply, b2]; rfl, (HasBoundedRootWord.mul rootData_mul_left (N := 3)
        ⟨[(i, 1), (j, b), (i, 1)], le_rfl, by simp [r, r'], 1, one_mem _, by simp [mul_assoc]⟩ first_index_card_le_two_pow_T).mono (by simp; omega) fun _ _ => id⟩
  obtain ⟨regularDiff, hAuxMem, p, q, r⟩ := k L hLSpec
  obtain ⟨t, t1, rfl⟩ := (γ.map B.subtype).exists_torus_eq_mul_of_same_weyl γ.two a r.G (fun s t z => b s t (by rwa [d, ← q])) p
  exact (r.mul rootData_mul_left (.tor t1)).mono (by simpa using l1) fun _ _ => id

end PureShimuraBounds2.FiniteGrowthAlgebra
