/- Reading edition
Expands theta products into Fourier series indexed by integer matrices and uses
coefficient uniqueness to characterize universal linear relations among those products.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates
import P.AdditionalResults.T.ThetaSeriesBasicIdentities

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

theorem hasSum_of_pointwise_eq {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem fourier_coeff_eq_zero {α d : Type} [Fintype d] {κ : α → d → ℤ} (i : Function.Injective κ) {B : α → ℂ}
    (h : ∀ u : d → ℝ, HasSum (fun a => B a * ex (2 * ∑ s, κ a s * u s)) 0) (a : α) : B a = 0 := by
  classical
  have s : Summable fun a => ‖B a‖ := by simpa [ex_zero2] using (h 0).summable.norm
  have S : Summable fun a => B a • UnitAddTorus.mFourier (κ a) :=
    .of_norm (by simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using s)
  have z : ∑' a, B a • UnitAddTorus.mFourier (κ a) = 0 := by
    ext x
    choose u hu using fun s => QuotientAddGroup.mk_surjective (x s)
    obtain rfl : x = fun s => (u s : UnitAddCircle) := funext fun s => (hu s).symm
    refine (ContinuousMap.hasSum_apply S.hasSum _).unique ?_
    refine hasSum_of_pointwise_eq (h u) fun a => ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
      Complex.ofReal_sum, Finset.mul_sum, ex_sum]
    refine congrArg _ (Finset.prod_congr rfl fun s _ => ?_)
    rw [ex]
    congr 1
    push_cast
    ring
  obtain ⟨L, hL⟩ : ∃ L : C(UnitAddTorus d, ℂ) →L[ℂ] _, ∀ k, L (UnitAddTorus.mFourier k) =
    UnitAddTorus.mFourierLp 2 k := ⟨_, fun _ => rfl⟩
  have := (innerSL ℂ (UnitAddTorus.mFourierLp 2 (κ a))).hasSum (L.hasSum (z ▸ S.hasSum))
  simp only [map_smul, hL, map_zero, innerSL_apply_apply, orthonormal_iff_ite.1 UnitAddTorus.orthonormal_mFourier,
    i.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  refine (hasSum_ite_eq a (B a)).unique (hasSum_of_pointwise_eq this fun b => ?_)
  by_cases e : b = a
  · simp [e]
  · simp [e, Ne.symm e]

theorem hasSum_finite_product {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine hasSum_of_pointwise_eq this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem hasSum_theta_torsion {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (b : LayeredIndex (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (1 / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (thetaChar Ω (withTensor (hpq2 b))) := by
  obtain ⟨c, c₀, hc⟩ := exists_posDef_l1_lower_bound h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (summable_exp_neg_abs.mul_left _) fun l => norm_thetaTerm_le (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := remaining_condition Ω (withTensor (hpq2 b)))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine hasSum_of_pointwise_eq (s.hasSum.mul_left (ex (hcLe2 (withTensor (hpq2 b)).1 ⬝ᵥ remaining_condition Ω (withTensor (hpq2 b))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← ex_add2, ← ex_add2]
  congr 1
  have e₁ : hcLe2 (withTensor (hpq2 b)).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [hcLe2, withTensor, hpq2, div_eq_inv_mul]
  have e₂ : hcLe2 (withTensor (hpq2 b)).2 = (r : ℂ)⁻¹ • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [hcLe2, withTensor, hpq2, div_eq_inv_mul]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [remaining_condition, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_mulVec_symm h.1 u w, two_smul]
  field_simp
  ring

theorem hasSum_theta_product_rows {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (m : Fin l → LayeredIndex (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (1 / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, thetaChar Ω (withTensor (hpq2 (m j)))) := by
  refine hasSum_of_pointwise_eq ((hasSum_finite_product fun j => hasSum_theta_torsion z h (m j)).tsum_fiberwise (shiftedGramEntry m)) fun M => ?_
  have e : shiftedGramEntry m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | shiftedGramEntry m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, shiftedGramEntry m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => shiftedGramEntry m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (1 / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f k => ?_
  rw [← (Finset.mem_filter.1 k).2, Finset.prod_mul_distrib, ← ex_sum, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (ex_ne_zero2 _), ih]
  · congr 2
    simp only [shiftedGramEntry, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem sum_theta_eq_zero_iff {g r l : ℕ} (z : r ≠ 0) (x : (Fin l → LayeredIndex (Fin g) r) → ℂ) :
    (∀ Ω, CellAssignment Ω → ∑ m, x m * ∏ j, thetaChar Ω (withTensor (hpq2 (m j))) = 0) ↔
      ∀ M, ∑ m, x m * row m (ex (1 / r ^ 2)) M = 0 := by
  have H : ∀ Ω, CellAssignment Ω → HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (1 / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, thetaChar Ω (withTensor (hpq2 (m j)))) := fun Ω h => by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (hasSum_theta_product_rows z h m).mul_left (x m)
  refine ⟨fun a M => ?_, fun a Ω h => (H Ω h).unique (by simpa only [a, zero_mul] using hasSum_zero)⟩
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine (mul_eq_zero.1 (fourier_coeff_eq_zero (κ := Function.uncurry) (B := fun M => (∑ m, x m * row m (ex (1 / r ^ 2)) M) *
    ex ((∑ i, M i i * Complex.I) / r ^ 2)) Function.uncurry_injective (fun u => ?_) M)).resolve_right (ex_ne_zero2 _)
  let Ω : Matrix (Fin g) (Fin g) ℂ := .of fun i i' =>
    (if i = i' then Complex.I else 0) + (r ^ 2 * (u (i, i') + u (i', i)) : ℝ)
  have h : CellAssignment Ω := by
    refine ⟨IsSymm.ext fun i j => by simp [Ω, eq_comm, add_comm], ?_⟩
    have : Ω.map Complex.im = 1 := by
      ext i j
      simp only [Ω, map_apply, of_apply, Complex.add_im, Complex.ofReal_im, one_apply]
      split_ifs <;> simp
    rw [this]
    exact PosDef.one
  convert a Ω h ▸ H Ω h using 2 with M
  by_cases y : ∀ i i', M i i' = M i' i
  · rw [mul_assoc, ← ex_add2]
    congr 2
    have : ∑ i, ∑ i', (M i i' : ℂ) * u (i', i) = ∑ i, ∑ i', (M i i' : ℂ) * u (i, i') := by
      rw [Finset.sum_comm]
      simp only [y _ _]
    simp only [Ω, of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Fintype.sum_prod_type, Function.uncurry_apply_pair, Complex.ofReal_add, Complex.ofReal_mul,
      mul_left_comm _ ((r ^ 2 : ℝ) : ℂ), ← Finset.mul_sum, this]
    push_cast
    generalize ∑ x, (M x x : ℂ) * Complex.I = t
    field_simp
    ring
  · have : ∀ m : Fin l → LayeredIndex (Fin g) r, row m (ex (1 / r ^ 2)) M = 0 := fun m =>
      Finset.sum_eq_zero fun f k => absurd (fun i i' => by
        rw [← (Finset.mem_filter.1 k).2]
        exact Finset.sum_congr rfl fun j _ => mul_comm ..) y
    simp only [this, mul_zero, Finset.sum_const_zero, zero_mul]

end diagonalEqualizer.K

end
