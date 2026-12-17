/- Reading edition
Proves that some constant C at least 1 works for every r and every positive kappa. There is a nonempty finite set of integer arrays with entries bounded by ((r + 1) * kappa) ^ 2 * C ^ r. For every positive N, the complement-weighted sum over places and levels of the finite entropies of the transformed modular grid lifts is at most r times the entropy of the identity, plus kappa times the tetrahedral number of r times `indicatorWeight`, plus r * (log (4 * (r + 1) * kappa) + 4). Warning: the `Variance` namespace holds the quadratic form and entropy estimates used here. Warning: `hKappaCast3` binds both kappa nonzero and kappa nonnegative in different places.
-/

module
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import P.Auxiliary.F.FiniteUniformEntropyInequalities
import P.Zeta.T.ThreeNodeMatrixTriangularization
import P.Zeta.Q.QuadraticEnergyAndWeightedSums
import P.Zeta.P.ProjectedCoordinateEntropyBounds
import P.Zeta.G.GaussianLatticeEnergySetExistence

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter

theorem exists_bounded_set_with_entropy_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r κ : ℕ), 1 ≤ κ →
    ∃ (E : Finset (Fin κ → Fin (r + 1) → ℤ)) (entryBound : ℝ), E.Nonempty ∧
      entryBound ≤ (((r + 1) * κ : ℕ) : ℝ) ^ 2 * C ^ r ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ entryBound) ∧
      ∀ (N : ℕ) [NeZero N],
        ∑ v, complementWeight v * ∑ i : Fin r,
            AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) =>
              fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
                transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
          r * AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) +
            κ * (tetrahedralNumber r : ℝ) * indicatorWeight + r * (Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 4) := by
  obtain ⟨C0, hC0Pos, hQ⟩ := invKernelQuadForm_equiv_sq_norm
  refine ⟨360 * C0 ^ 2, by nlinarith, ?_⟩
  intro r κ hκ
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    refine ⟨{0}, 0, Finset.singleton_nonempty _, by positivity, ?_, ?_⟩
    · intro y hy k l
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
    · intro N _
      have hN : tetrahedralNumber 0 = 0 := by
        unfold tetrahedralNumber
        exact Nat.choose_eq_zero_of_lt (by norm_num)
      simp [hN]
  have hOneLeCard : (1 : ℝ) ≤ (((r + 1) * κ : ℕ) : ℝ) := by
    have : 1 ≤ (r + 1) * κ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
    exact_mod_cast this
  have hCardCast : (((r + 1) * κ : ℕ) : ℝ) = ((r : ℝ) + 1) * κ := by push_cast; ring
  set d : ℝ := (((r + 1) * κ : ℕ) : ℝ) with hd
  have hOneLeC0Pow : 1 ≤ C0 ^ r := one_le_pow₀ hC0Pos
  have hC0PowNonneg : 0 ≤ C0 ^ r := zero_le_one.trans hOneLeC0Pow
  set P : ℝ := (3 * C0) ^ r with hP
  have hP1 : C0 ^ r ≤ P := pow_le_pow_left₀ (by linarith) (by linarith) r
  have hOneLeP2 : 1 ≤ P := hOneLeC0Pow.trans hP1
  set R : ℝ := 15 * d * P with hR
  have hRPos : 0 < R := by rw [hR]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hSqrtTwoPi : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have key : P * (1 / 3) ^ r = C0 ^ r := by rw [hP, ← mul_pow]; congr 1; ring
  have hσ : ∀ v l, 14 * d ≤ R * sd r v l * Real.sqrt (2 * Real.pi) := by
    intro v l
    have h1 := third_pow_le_sd r v l
    have h2 : 0 ≤ 15 * d * P := mul_nonneg (by linarith) (by linarith)
    have h3 : 15 * d * P * (1 / 3) ^ r ≤ 15 * d * P * sd r v l := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ 15 * d * P * sd r v l := mul_nonneg h2 (Variance.sd_pos r v l).le
    have h5 : 15 * d * P * (1 / 3) ^ r = 15 * d * C0 ^ r := by rw [mul_assoc, key]
    rw [hR]
    nlinarith only [h3, h4, h5, hSqrtTwoPi, hOneLeC0Pow, hOneLeCard]
  obtain ⟨E, hENonempty, hQuadFormLt, hE6⟩ := Variance.exists_lattice_set_energy_bound hκ hRPos (fun l => hσ 2 l)
  rw [← hd] at hQuadFormLt hE6
  have hRFactorNonneg : 0 ≤ R * (8 * d * C0 ^ r) := mul_nonneg hRPos.le (by nlinarith only [hOneLeCard, hC0PowNonneg])
  refine ⟨E, R * (8 * d * C0 ^ r), hENonempty, ?_, ?_, ?_⟩
  · have e1 : R * (8 * d * C0 ^ r) = 120 * d ^ 2 * (3 * C0 ^ 2) ^ r := by
      rw [hR, hP, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have e2 : (360 * C0 ^ 2) ^ r = 120 ^ r * (3 * C0 ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have h120 : (120 : ℝ) ≤ 120 ^ r := le_self_pow₀ (by norm_num) hr.ne'
    have hX : 0 ≤ d ^ 2 * (3 * C0 ^ 2) ^ r := by positivity
    rw [e1, e2]
    nlinarith only [mul_le_mul_of_nonneg_right h120 hX]
  · intro y hy k l
    have hq := hQuadFormLt y hy
    have hFormNonneg : ∀ x : Fin (r + 1) → ℝ, 0 ≤ IsQuadraticBound r x := fun x => by
      rw [← sum_sq_inv_mulVec_eq_quadForm r 0 x]; positivity
    have hk : IsQuadraticBound r (fun l => (y k l : ℝ)) ≤ Variance.sumRowQuadraticForms r κ (fun k l => (y k l : ℝ)) := by
      unfold Variance.sumRowQuadraticForms
      exact Finset.single_le_sum (f := fun k => IsQuadraticBound r (fun l => (y k l : ℝ)))
        (fun k _ => hFormNonneg _) (Finset.mem_univ k)
    have hl : (y k l : ℝ) ^ 2 ≤ ∑ l', (y k l' : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun l' => (y k l' : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h2 := (hQ r (fun l => (y k l : ℝ))).2
    have hOneLeFactor : 1 ≤ 8 * d * C0 ^ r := by nlinarith only [hOneLeCard, hOneLeC0Pow]
    have hFactorLeSq : 8 * d * C0 ^ r ≤ (8 * d * C0 ^ r) ^ 2 := by nlinarith only [hOneLeFactor]
    have hYCoordSqLe : (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hk.trans hq.le) hC0PowNonneg
      linarith only [hl, h2, this]
    have hsq : (y k l : ℝ) ^ 2 ≤ (R * (8 * d * C0 ^ r)) ^ 2 := by
      calc (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := hYCoordSqLe
        _ = R ^ 2 * (8 * d * C0 ^ r) := by ring
        _ ≤ R ^ 2 * (8 * d * C0 ^ r) ^ 2 := mul_le_mul_of_nonneg_left hFactorLeSq (sq_nonneg R)
        _ = (R * (8 * d * C0 ^ r)) ^ 2 := by ring
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hRFactorNonneg)
  intro N _
  haveI : Nonempty E := hENonempty.to_subtype
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hOneLeCastN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hCastNNeZero : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hRNeZero : R ≠ 0 := hRPos.ne'
  have hNRPos : 0 < (N : ℝ) * R := mul_pos (by linarith) hRPos
  have h1 := Variance.weighted_entropy_sum_le (Ω := E × (Fin κ → Fin (r + 1) → ZMod N)) (κ := κ)
    (fun ω => liftResidueArray (N := N) ω.1.1 ω.2) hNRPos
  beta_reduce at h1
  refine h1.trans ?_
  have hper : ∀ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      Variance.sumRowQuadraticForms r κ (fun k l => (liftResidueArray (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2) ≤
        Variance.sumRowQuadraticForms r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4 := by
    intro ω
    set y : Fin κ → Fin (r + 1) → ℝ := fun k l => (ω.1.1 k l : ℝ) with hy
    set u : Fin κ → Fin (r + 1) → ℝ := fun k l => ((ω.2 k l).val : ℝ) / N with hu
    have hT : (fun k l => (liftResidueArray (N := N) ω.1.1 ω.2 k l : ℝ)) = (N : ℝ) • (y + u) := by
      funext k l
      have e : (N : ℝ) * (((ω.2 k l).val : ℝ) / N) = (ω.2 k l).val := by field_simp
      simp only [liftResidueArray, hy, hu, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [mul_add, e]
    have hQuadFormScaleEq : Variance.sumRowQuadraticForms r κ (fun k l => (liftResidueArray (N := N) ω.1.1 ω.2 k l : ℝ)) =
        (N : ℝ) ^ 2 * Variance.sumRowQuadraticForms r κ (y + u) := by
      rw [hT, Variance.totalQuadForm_smul]
    obtain ⟨X, hX2, hXe⟩ := Variance.exists_cross_term r κ y u
    have hy0 := Variance.totalQuadForm_nonneg r κ y
    have hu0 := Variance.totalQuadForm_nonneg r κ u
    have hyb : Variance.sumRowQuadraticForms r κ y < 8 * d * R ^ 2 := hQuadFormLt _ ω.1.2
    have hu1 : ∀ k l, (u k l) ^ 2 ≤ 1 := by
      intro k l
      have hCastNPos : (0 : ℝ) < N := by linarith
      have h0 : (0 : ℝ) ≤ u k l := div_nonneg (Nat.cast_nonneg _) hCastNPos.le
      have hUCoordLeOne : u k l ≤ 1 := by
        rw [hu]
        rw [div_le_one hCastNPos]
        exact_mod_cast (ZMod.val_lt (ω.2 k l)).le
      nlinarith only [h0, hUCoordLeOne]
    have hUFormLe : ∀ k, IsQuadraticBound r (u k) ≤ C0 ^ r * (r + 1) := by
      intro k
      have h := (hQ r (u k)).1
      have hs : ∑ l, (u k l) ^ 2 ≤ ∑ _l : Fin (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => hu1 k l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      push_cast at hs
      linarith only [h, mul_le_mul_of_nonneg_left hs hC0PowNonneg]
    have hUQuadFormLePd : Variance.sumRowQuadraticForms r κ u ≤ P * d := by
      calc Variance.sumRowQuadraticForms r κ u = ∑ k, IsQuadraticBound r (u k) := rfl
        _ ≤ ∑ _k : Fin κ, C0 ^ r * (r + 1) := Finset.sum_le_sum fun k _ => hUFormLe k
        _ = C0 ^ r * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardCast]; ring
        _ ≤ P * d := mul_le_mul_of_nonneg_right hP1 (by linarith)
    have hPLeSq : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [hOneLeP2]) hOneLeP2
    have hDSqPLeRSq : 200 * d ^ 2 * P ≤ R ^ 2 := by
      have e : (15 * d * P) ^ 2 = 225 * (d ^ 2 * P ^ 2) := by ring
      have h0 : 0 ≤ d ^ 2 * P := mul_nonneg (sq_nonneg d) (by linarith only [hOneLeP2])
      rw [hR, e]; linarith only [mul_le_mul_of_nonneg_left hPLeSq (sq_nonneg d), h0]
    have hXSqLe : X ^ 2 ≤ 8 * d ^ 2 * R ^ 2 * P := by
      calc X ^ 2 ≤ Variance.sumRowQuadraticForms r κ y * Variance.sumRowQuadraticForms r κ u := hX2
        _ ≤ (8 * d * R ^ 2) * (P * d) :=
          mul_le_mul hyb.le hUQuadFormLePd hu0 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hOneLeCard])) (sq_nonneg R))
        _ = 8 * d ^ 2 * R ^ 2 * P := by ring
    have hXLeRSqDivFive : X ≤ R ^ 2 / 5 := by
      nlinarith only [hXSqLe, mul_le_mul_of_nonneg_left hDSqPLeRSq (sq_nonneg R), sq_nonneg R, sq_nonneg X]
    have hUQuadFormLeRSqDivTwenty : Variance.sumRowQuadraticForms r κ u ≤ R ^ 2 / 20 := by
      have h0 : 0 ≤ P * d := mul_nonneg (by linarith only [hOneLeP2]) (by linarith only [hOneLeCard])
      nlinarith only [hUQuadFormLePd, hDSqPLeRSq, mul_le_mul_of_nonneg_left hOneLeCard h0, sq_nonneg R]
    have hTwoRSqPos : 0 < 2 * R ^ 2 := by positivity
    rw [hQuadFormScaleEq, hXe]
    rw [show (N : ℝ) ^ 2 * (Variance.sumRowQuadraticForms r κ y + 2 * X + Variance.sumRowQuadraticForms r κ u) / (2 * ((N : ℝ) * R) ^ 2) =
        (Variance.sumRowQuadraticForms r κ y + 2 * X + Variance.sumRowQuadraticForms r κ u) / (2 * R ^ 2) by field_simp]
    rw [div_add' _ _ _ hTwoRSqPos.ne', div_le_div_iff_of_pos_right hTwoRSqPos]
    linarith only [hXLeRSqDivFive, hUQuadFormLeRSqDivTwenty, sq_nonneg R]
  have hECardPos : (0 : ℝ) < E.card := by exact_mod_cast hENonempty.card_pos
  have hZModArrayCardPos : (0 : ℝ) < Fintype.card (Fin κ → Fin (r + 1) → ZMod N) := by
    exact_mod_cast Fintype.card_pos
  have hProductSumBound : (∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      Variance.sumRowQuadraticForms r κ (fun k l => (liftResidueArray (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2)) /
        (Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) : ℝ) ≤
      (∑ y ∈ E, Variance.sumRowQuadraticForms r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card + 1 / 4 := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hper ω
    have hProductSum : ∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
        (Variance.sumRowQuadraticForms r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4) =
        (Fintype.card (Fin κ → Fin (r + 1) → ZMod N) : ℝ) *
          (∑ y ∈ E, Variance.sumRowQuadraticForms r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2) + E.card / 4) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_coe_sort E (fun y => Variance.sumRowQuadraticForms r κ (fun k l => (y k l : ℝ)) /
          (2 * R ^ 2)), Fintype.card_coe]
      ring
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hsum
      _ = _ := hProductSum
      _ = _ := by field_simp
  have hRSubLNonneg : ∀ l : Fin (r + 1), 0 ≤ (r : ℝ) - ((l : ℕ) : ℝ) := by
    intro l
    have : ((l : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    linarith only [this]
  have hLogScaledSdAddOneLe : ∀ v l, Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d) +
        Real.log (sd r v l) := by
    intro v l
    have hSdPos := Variance.sd_pos r v l
    have hSqrtPos3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hx : 0 < R * sd r v l * Real.sqrt (2 * Real.pi) := mul_pos (mul_pos hRPos hSdPos) hSqrtPos3
    have h1 := Variance.log_mul_add_one_le hN1 hx
    have h2 : Real.log (R * sd r v l * Real.sqrt (2 * Real.pi)) =
        Real.log R + Real.log (sd r v l) + Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_mul (mul_pos hRPos hSdPos).ne' hSqrtPos3.ne', Real.log_mul hRNeZero hSdPos.ne']
    have h3 : 1 / (R * sd r v l * Real.sqrt (2 * Real.pi)) ≤ 1 / (14 * d) :=
      one_div_le_one_div_of_le (by linarith) (hσ v l)
    rw [show (N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) =
      N * (R * sd r v l * Real.sqrt (2 * Real.pi)) by ring]
    linarith only [h1, h2, h3]
  set c0 : ℝ := Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d)
    with hc0
  have hS1 : ∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
      Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      r * (r + 1) * c0 + (r * ∑ l, Real.log (sd r 2 l) + (tetrahedralNumber r : ℝ) * indicatorWeight) := by
    calc _ ≤ ∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
          (c0 + Real.log (sd r v l)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hLogScaledSdAddOneLe v l) (hRSubLNonneg l))
            (Variance.complement_weight_pos v).le
      _ = (∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ))) * c0 +
          ∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [weighted_sum_log_sd_eq r 2]
          simp only [Variance.sum_fin_sub_index]
          rw [← Finset.sum_mul, Variance.sum_unitA_eq_two]
          ring
  have hSumLogSdEq : ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
      (r + 1) * (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + ∑ l, Real.log (sd r 2 l) := by
    have hSqrtPos3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have e : ∀ l : Fin (r + 1), Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
        (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + Real.log (sd r 2 l) := by
      intro l
      have hSdPos := Variance.sd_pos r 2 l
      rw [Real.log_mul (mul_pos hRPos hSdPos).ne' hSqrtPos3.ne', Real.log_mul hRNeZero hSdPos.ne']
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hSumLogSdEq] at hE6
  have hpr : ∀ a : E × (Fin κ → Fin (r + 1) → ZMod N),
      AuxiliaryTheory.FiniteEntropy.prob (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω = a) =
        1 / Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) := by
    intro a
    unfold AuxiliaryTheory.FiniteEntropy.prob
    rw [Finset.card_eq_one.2 ⟨a, by ext; simp⟩]
    simp
  have hH : AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) =
      Real.log E.card + κ * ((r + 1) * Real.log N) := by
    rw [AuxiliaryTheory.FiniteEntropy.entropy_eq_log_card_of_uniform hpr, Fintype.card_prod, Fintype.card_coe]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.log_mul hECardPos.ne' (pow_ne_zero _ (pow_ne_zero _ hCastNNeZero)), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hKappaFactorEq : (κ : ℝ) * ((r : ℝ) * (r + 1) * (1 / (14 * d))) = r / 14 := by
    have hKappaCast3 : (κ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [hCardCast]
    field_simp
  rw [hH]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hKappaCast3 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have A1 := mul_le_mul_of_nonneg_left hProductSumBound hr0
  have A2 := mul_le_mul_of_nonneg_left hS1 hKappaCast3
  have hScaledEBound := mul_le_mul_of_nonneg_left hE6 hr0
  rw [hc0] at A2
  linarith only [A1, A2, hScaledEBound, hKappaFactorEq, hr0]

end ZetaTheory.Filter
