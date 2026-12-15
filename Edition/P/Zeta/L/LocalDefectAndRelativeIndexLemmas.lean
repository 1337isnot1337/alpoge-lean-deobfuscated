/- Reading edition
Collects monotonicity of the local defect, the relative index of polynomial multiplication
matrices in terms of the ℓ-adic valuation of the constant term, and tensor-power relative
index estimates.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.L.LocalRelativeIndexOfPolynomials
public import P.Auxiliary.D.DeterminantPadicValuationOfMatrixMaps

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial
open scoped ENNReal

variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem local_defect_mono (ℓ : Nat.Primes) {P : Matrix κ ι ℤ} (hP : Function.Injective P.mulVec)
    {S S' : A.M.Sub ι} (h : S' ≤ S) : A.localMapDefect ℓ P S' ≤ A.localMapDefect ℓ P S := by
  classical
  have hInfComapBotEqBot : S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ P) ⊥ = ⊥ := by
    have hb : A.placeImage ℓ (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ P) ⊥) = ⊥ := by
      rw [ArithmeticModel.lift_kernel ℓ P S]
      exact AuxiliaryTheory.SubmoduleGrowthTheory.inf_ker_eq_bot_of_mulVec_injective A ℓ hP (A.pure2 ℓ S).1.1
    have hlg : FiniteRankModel.size2 (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ P) ⊥) = 0 := by
      rw [← (A.pure2 ℓ _).2, hb]
      exact ((A.pl ℓ).T.saturated_bot_growth_rate (ι := ι)).2
    by_contra hNonzero
    have hlt := FiniteRankModel.dim_strictMono (bot_lt_iff_ne_bot.mpr hNonzero)
    rw [FiniteRankModel.dim_bot, hlg] at hlt
    exact lt_irrefl _ hlt
  have hS : S ⊓ (S' ⊔ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ P) ⊥) = S' := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm, hInfComapBotEqBot, sup_bot_eq]
  have key : (A.placeImage ℓ S).map P ⊓ A.placeImage ℓ (S'.map (intMatrixCast ℚ P)) = (A.placeImage ℓ S').map P := by
    rw [← SubmoduleModel.Sub.map_inf_comap, ← A.frobeniusLift_comap ℓ P S (S'.map (intMatrixCast ℚ P)), SubmoduleModel.Sub.comap_map_eq2, hS]
  have hm : A.placeImage ℓ (S'.map (intMatrixCast ℚ P)) ≤ A.placeImage ℓ (S.map (intMatrixCast ℚ P)) :=
    (A.placeImage ℓ).monotone (SubmoduleModel.Sub.map_mono2 _ h)
  have hle := MeasuredSystem.rel_inf_le _ (A.placeImage ℓ (S.map (intMatrixCast ℚ P))) ((A.placeImage ℓ S).map P)
    (A.placeImage ℓ (S'.map (intMatrixCast ℚ P)))
  rw [inf_eq_right.mpr hm, key] at hle
  exact hle

theorem rel_map_poly_eq_const_valuation (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (hIndexJ : (J.map (intMatrixCast ℚ (multMatrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.placeImage ℓ J) ((A.placeImage ℓ J).map (multMatrix f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * FiniteRankModel.size2 J) :=
  Loc.LocalIndex2.rel_map_poly_eq_const_coeff ℓ hIndexJ hf

theorem rel_tensor_pow_le_mul (T : Closed2) {I J : T.Sub ι} (hI : I ∈ T.C ι) (hIndexJ : J ∈ T.C ι) (h : I ≤ J) (e : ℕ) :
    T.rel J (I ⊔ T.scale2 e J) ≤ e * T.rel J (I ⊔ T.scale2 1 J) := by
  classical
  induction e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [T.shift_zero hIndexJ, sup_eq_right.mpr h]
    exact T.rel_eq_zero_of_le le_rfl
  | succ n ih =>
    push_cast
    have hle : I ⊔ T.scale2 ((n : ℝ) + 1) J ≤ I ⊔ T.scale2 (n : ℝ) J :=
      sup_le_sup_left (T.shift_antitone (by linarith) hIndexJ) I
    have hSupTensorPowLeJ : I ⊔ T.scale2 (n : ℝ) J ≤ J := sup_le h (T.pow_le_pow_of_le _ (Nat.cast_nonneg n) J hIndexJ)
    rw [T.rel_add hle hSupTensorPowLeJ]
    have e1 : T.rel (I ⊔ T.scale2 (n : ℝ) J) (I ⊔ T.scale2 ((n : ℝ) + 1) J) =
        T.rel (T.scale2 (n : ℝ) J) (I ⊔ T.scale2 ((n : ℝ) + 1) J) := by
      have e0 := T.rel_map (1 : Matrix ι ι ℤ) (T.scale2 (n : ℝ) J) (I ⊔ T.scale2 ((n : ℝ) + 1) J)
      rw [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] at e0
      rw [← e0]
      congr 1
      exact le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (sup_le le_sup_right hle)
    have hTensorPowSupLe : T.scale2 (n : ℝ) (I ⊔ T.scale2 1 J) ≤ I ⊔ T.scale2 ((n : ℝ) + 1) J := by
      rw [T.shift_sup _ hI (T.tensorPow_mem 1 J hIndexJ), ← T.shift_add5 _ _ hIndexJ]
      exact sup_le_sup_right (T.pow_le_pow_of_le _ (Nat.cast_nonneg n) I hI) _
    have step : T.rel (I ⊔ T.scale2 (n : ℝ) J) (I ⊔ T.scale2 ((n : ℝ) + 1) J) ≤ T.rel J (I ⊔ T.scale2 1 J) := by
      rw [e1, ← T.rel_tensor_self (n : ℝ) hIndexJ (Sublattice.sup_mem hI (T.tensorPow_mem 1 J hIndexJ))]
      calc T.rel (T.scale2 (n : ℝ) J) (I ⊔ T.scale2 ((n : ℝ) + 1) J)
          ≤ T.rel (T.scale2 (n : ℝ) J) (T.scale2 (n : ℝ) (I ⊔ T.scale2 1 J)) +
            T.rel (T.scale2 (n : ℝ) (I ⊔ T.scale2 1 J)) (I ⊔ T.scale2 ((n : ℝ) + 1) J) := MeasuredSystem.rel_triangle _ _ _ _
        _ = T.rel (T.scale2 (n : ℝ) J) (T.scale2 (n : ℝ) (I ⊔ T.scale2 1 J)) := by rw [T.rel_eq_zero_of_le hTensorPowSupLe, add_zero]
    calc T.rel J (I ⊔ T.scale2 (n : ℝ) J) + T.rel (I ⊔ T.scale2 (n : ℝ) J) (I ⊔ T.scale2 ((n : ℝ) + 1) J)
        ≤ n * T.rel J (I ⊔ T.scale2 1 J) + T.rel J (I ⊔ T.scale2 1 J) := add_le_add ih step
      _ = ((n : ℝ≥0∞) + 1) * T.rel J (I ⊔ T.scale2 1 J) := by ring

theorem rel_tensor_one_eq_growth_diff (T : Closed2) {I J : T.Sub ι} (hI : T.isIntegralSaturated I) (hIndexJ : T.isIntegralSaturated J) (h : I ≤ J) :
    T.rel J (I ⊔ T.scale2 1 J) = ENNReal.ofReal (T.growthRate J - T.growthRate I) := by
  classical
  have hJ1 := hIndexJ.rel_tensor_self (t := 1) zero_le_one
  have hI1 := hI.rel_tensor_self (t := 1) zero_le_one
  rw [one_mul] at hJ1 hI1
  have hAddRelation := T.rel_add (le_sup_right : T.scale2 1 J ≤ I ⊔ T.scale2 1 J) (sup_le h (T.pow_le_pow_of_le 1 zero_le_one J hIndexJ.1))
  have e2 : T.rel (I ⊔ T.scale2 1 J) (T.scale2 1 J) = T.rel I (T.scale2 1 I) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.scale2 1 J)
    rw [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] at e0
    rw [e0, ← T.rel_refl I (T.scale2 1 J)]
    congr 1
    rw [← hIndexJ.2.2 1 zero_le_one, ← hI.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2, hI1] at hAddRelation
  have hrk : 0 ≤ T.growthRate I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hrk, hAddRelation, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem rel_tensor_one_eq_growth_diff_of_mem (T : Closed2) {I J : T.Sub ι} (hI : I ∈ T.C ι) (hIndexJ : T.isIntegralSaturated J) (h : I ≤ J) :
    T.rel J (I ⊔ T.scale2 1 J) = ENNReal.ofReal (T.growthRate J - T.growthRate I) := by
  classical
  have hJ1 := hIndexJ.rel_tensor_self (t := 1) zero_le_one
  rw [one_mul] at hJ1
  have hAddRelation := T.rel_add (le_sup_right : T.scale2 1 J ≤ I ⊔ T.scale2 1 J) (sup_le h (T.pow_le_pow_of_le 1 zero_le_one J hIndexJ.1))
  have e2 : T.rel (I ⊔ T.scale2 1 J) (T.scale2 1 J) = T.rel I (T.scale2 1 (T.o.pow ι)) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.scale2 1 J)
    rw [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] at e0
    rw [e0, ← T.rel_refl I (T.scale2 1 J), ← T.rel_refl I (T.scale2 1 (T.o.pow ι))]
    congr 1
    rw [← hIndexJ.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2] at hAddRelation
  have hNonzero : T.rel I (T.scale2 1 (T.o.pow ι)) ≠ ⊤ := fun ht =>
    ENNReal.ofReal_ne_top (hAddRelation.trans (by rw [ht]; exact add_top _))
  have hrk : ENNReal.ofReal (T.growthRate I) = T.rel I (T.scale2 1 (T.o.pow ι)) := ENNReal.ofReal_toReal hNonzero
  have hIValueNonneg : 0 ≤ T.growthRate I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hIValueNonneg, hAddRelation, hrk, ENNReal.add_sub_cancel_right hNonzero]

theorem exists_poly_mul_truncation {σ : Type} [Fintype σ] (shifts : σ → ℤ) (hd : ∀ s, shifts s ≠ 0) (n : σ → ℕ)
    (b : ℕ) : ∃ f' : ℤ[X], ∀ i < b,
      ((∏ s, (Polynomial.X + Polynomial.C (shifts s)) ^ n s) * f').coeff i =
        if i = 0 then ∏ s, shifts s ^ (n s + b) else 0 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X]) ^ b}) with hq
  have hx : q (Polynomial.X ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : ∀ s, q ((Polynomial.X + Polynomial.C (shifts s)) ^ n s) ∣ q (Polynomial.C (shifts s ^ (n s + b))) := by
    intro s
    have hmem : (q (Polynomial.X + Polynomial.C (shifts s)) + -q Polynomial.X) ^ (n s + b) ∈
        Ideal.span {q ((Polynomial.X + Polynomial.C (shifts s)) ^ n s)} := by
      apply Ideal.add_pow_mem_of_pow_mem_of_le (m := n s) (n := b)
      · rw [← map_pow]
        exact Ideal.mem_span_singleton_self _
      · rw [neg_pow, ← map_pow q, hx, mul_zero]
        exact Ideal.zero_mem _
      · omega
    rw [Ideal.mem_span_singleton] at hmem
    convert hmem using 1
    rw [← map_neg, ← map_add, ← map_pow]
    congr 1
    rw [map_pow]
    ring
  obtain ⟨w, hw⟩ : q (∏ s, (Polynomial.X + Polynomial.C (shifts s)) ^ n s) ∣
      q (Polynomial.C (∏ s, shifts s ^ (n s + b))) := by
    rw [map_prod q, map_prod Polynomial.C, map_prod q]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => hs s
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨f', fun i hi => ?_⟩
  have hmem := Ideal.Quotient.eq.mp (show q ((∏ s, (Polynomial.X + Polynomial.C (shifts s)) ^ n s) * f') =
      q (Polynomial.C (∏ s, shifts s ^ (n s + b))) by rw [map_mul]; exact hw.symm)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have hi' := hmem i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_zero] at hi'
  exact hi'

theorem rel_eq_rel_map_add_rel_kernel (T : Closed2) {A' B : T.Sub ι} (hA : A' ∈ T.C ι) (hB : B ∈ T.C ι) (h : B ≤ A')
    (r : Matrix κ ι ℤ) :
    T.rel A' B = T.rel (A'.map r : T.Sub κ) (B.map r) +
      T.rel (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥) (B ⊓ SubmoduleModel.Sub.comap2 r ⊥) := by
  classical
  have hKA : A' ⊓ SubmoduleModel.Sub.comap2 r ⊥ ≤ A' := inf_le_left
  have hInfSupComapEq : A' ⊓ (B ⊔ SubmoduleModel.Sub.comap2 r ⊥) = B ⊔ (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm]
  have h1 : T.rel (A'.map r : T.Sub κ) (B.map r) = T.rel A' (B ⊔ (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥)) := by
    have e0 := T.rel_map r A' (B.map r)
    rw [← SubmoduleModel.Sub.map_sup2, sup_eq_left.mpr h, SubmoduleModel.Sub.comap_map_eq2] at e0
    rw [e0, ← T.rel_refl A' (B ⊔ SubmoduleModel.Sub.comap2 r ⊥), hInfSupComapEq]
  have h2 : T.rel (B ⊔ (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥)) B =
      T.rel (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥) (B ⊓ SubmoduleModel.Sub.comap2 r ⊥) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥) B
    rw [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one, sup_comm] at e0
    rw [e0, ← T.rel_refl (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥) B, ← T.rel_refl (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥) (B ⊓ _)]
    congr 1
    exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left)
  rw [T.rel_add (le_sup_left : B ≤ B ⊔ (A' ⊓ SubmoduleModel.Sub.comap2 r ⊥)) (sup_le h hKA), h1, h2]

end ZetaTheory.Probabilistic
