/- Reading edition
Transfers weighted filtration bounds to a fixed-dimension variable space and shows, for
large primes, that a polynomial of bounded weight with high-order vanishing at small
integer translates must be zero.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality
public import Q.SpecialSubvarieties.L.LowWeightPolynomialsUseBaseVariables

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def evalCoeffs (v : CoordIndex fun _ : Fin d => n) : WittAuxiliary.V d := v.1

theorem coordEmbed_injective : Function.Injective (evalCoeffs : CoordIndex (fun _ : Fin d => n) → WittAuxiliary.V d) :=
  fun _ _ h => Subtype.ext h

theorem indicatorWeight_univ {ι : Type} [Fintype ι] [DecidableEq ι] : indicatorWeight2 (Finset.univ : Finset ι) = 1 :=
  funext fun l => if_pos (Finset.mem_univ l)

theorem weight_mapDomain_eq_indexWeight (a : WittMultiIndex fun _ : Fin d => n) :
    (Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain evalCoeffs) : ℝ) = indexWeight p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain evalCoeffs) =
      Finsupp.weight (scaledCoordWeight p n Finset.univ) a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
    | single v k =>
      rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
      simp only [scaledCoordWeight, Finset.mem_univ, if_true, Nat.sub_self, add_zero, WittAuxiliary.slotVectorWeight, evalCoeffs]
  have h := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  rw [indicatorWeight_univ] at h
  rw [e, mul_div_assoc', eq_div_iff hp, h]

variable {K : Type} [Field K]

theorem exists_support_mapDomain {Q : CoordPolynomial K fun _ : Fin d => n} {b : WittAuxiliary.V d →₀ ℕ}
    (hb : b ∈ (rename evalCoeffs Q).support) : ∃ a ∈ Q.support, b = a.mapDomain evalCoeffs := by
  classical
  rw [support_rename_of_injective coordEmbed_injective] at hb
  exact (Finset.mem_image.1 hb).imp fun a ⟨ha, e⟩ => ⟨ha, e.symm⟩

theorem weightAtMost_rename_degeneration {N : ℝ} {Q : CoordPolynomial K fun _ : Fin d => n} (hQ : Q ∈ weightAtMost p _ K 1 N) :
    WittAuxiliary.WeightedDegeneration (WittAuxiliary.slotVectorWeight p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename evalCoeffs Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_mapDomain hb
  apply Nat.le_floor
  rw [weight_mapDomain_eq_indexWeight]
  gcongr
  exact mem_weightAtMost_iff.1 hQ a ha

theorem weightAbove_rename {θ : ℝ} (hθ : 0 < θ) {Q : CoordPolynomial K fun _ : Fin d => n} (hQ : Q ∈ weightAbove p _ K 1 θ) :
    WittAuxiliary.WeightedOrderAtLeast (WittAuxiliary.slotVectorWeight p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename evalCoeffs Q) := by
  have hc : (0 : ℝ) < (p : ℝ) ^ n / p := by have := (Fact.out : p.Prime).pos; positivity
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_mapDomain hb
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), weight_mapDomain_eq_indexWeight]
  gcongr
  exact mem_weight_gt_iff.1 hQ a ha

theorem rename_supported_low (Q : CoordPolynomial K fun _ : Fin d => n) :
    rename evalCoeffs Q ∈ supported K {v : WittAuxiliary.V d | WittAuxiliary.variableRank v < n * d} := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename evalCoeffs Q)).trans ?_
  intro v hvMemImage
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hvMemImage)
  show u.1.2 * d + (u.1.1 : ℕ) < n * d
  have h := Nat.mul_le_mul_right d (show u.1.2 + 1 ≤ n from u.2)
  rw [add_mul] at h
  have := u.1.1.2
  omega

theorem translate_rename_comm (z : CoordinateFamily p (Fin d) K) (Q : CoordPolynomial K fun _ : Fin d => n) :
    WittAuxiliary.trans z (rename evalCoeffs Q) = rename evalCoeffs (translateWitt _ K z Q) := by
  rw [translateWitt, ev_map_eq, WittAuxiliary.trans, WittAuxiliary.ev, aeval_rename]
  change ev K (fun _ : Fin d => n) (fun i => WittAuxiliary.constantLift p K _ (z i) + WittAuxiliary.wittVariables p K i) Q = _
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
  rw [CoordinateFamily.map_add2, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [CoordinateFamily.map, WittAuxiliary.constantLift]
  · refine TruncatedWittVector.ext fun j => ?_
    simp [WittVector.coeff_truncate, CoordinateFamily.map, wittVariables, WittAuxiliary.wittVariables, j.2, evalCoeffs]
    exact (rename_X (R := K) evalCoeffs (⟨(i, j), j.2⟩ : CoordIndex fun _ : Fin d => n)).symm

omit [Fact p.Prime] in
theorem eq_zero_of_eval_box_eq_zero [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  let S : Finset K := (Finset.range (D + 1)).image Nat.cast
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb => CharP.natCast_injOn_Iio K p
      (show a < p by simp at ha; omega) (show b < p by simp at hb; omega), Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S) (fun i => ?_) fun x hx => ?_
  · rw [hS]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    convert h (fun i => (k i : ℤ)) (fun i => by have := Finset.mem_range.1 (hk i); omega) using 3
    exact funext fun i => by simp [hkx]

theorem exists_bounded_coeffs_det_ne_zero (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoordPolynomial K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0 := by
  obtain ⟨B, hB⟩ := WittAuxiliary.exists_uniform_vanishing_polynomial (n * d) M
  refine ⟨B, fun p _ hpBound K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hNeZero15
  have hFloorNLeMulFloorSucc : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    apply Nat.floor_le_of_le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := by gcongr
      _ = M * (θ * ((p : ℝ) ^ n / p)) := by ring
      _ ≤ M * ((⌊θ * ((p : ℝ) ^ n / p)⌋₊ : ℝ) + 1) := by gcongr; exact (Nat.lt_floor_add_one _).le
      _ = ((M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have hRenameNeZero : rename evalCoeffs Q ≠ 0 := fun h =>
    hNeZero15 (rename_injective evalCoeffs coordEmbed_injective (h.trans (map_zero _).symm))
  obtain ⟨H, hHNeZero, hEigen, hHBound⟩ := hB (WittAuxiliary.shift_isEigen (p := p) (n := d) (k := K)) (rename evalCoeffs Q) _ _
    hRenameNeZero (rename_supported_low Q) (weightAtMost_rename_degeneration hQ) (Nat.succ_pos _) hFloorNLeMulFloorSucc
  obtain ⟨H₀, rfl, hBaseEigen⟩ := WittAuxiliary.ZeroSlotReduction.exists_zero_slot_poly_of_degree_lt hpBound hEigen
  apply hHNeZero
  suffices hz : H₀ = 0 by rw [hz, map_zero]
  refine eq_zero_of_eval_box_eq_zero hpBound hBaseEigen fun ω hOmegaMem5 => ?_
  have key := hHBound (WittAuxiliary.trans (integerWittPoint p K ω)) (WittAuxiliary.trans_isSplitGadget _) (WittAuxiliary.trans_compatible_shift _) (by
    rw [translate_rename_comm]
    exact weightAbove_rename hθ (hω ω hOmegaMem5))
  rw [WittAuxiliary.constantCoeff_trans, WittAuxiliary.ev, aeval_rename] at key
  simpa [Function.comp_def, integerWittPoint_coeff_zero, aeval_eq_eval] using key

end AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
