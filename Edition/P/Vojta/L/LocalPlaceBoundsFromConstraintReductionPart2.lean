/- Reading edition
Proves the packaged valuation-cover transfer assembly statement. For a place, some
maximal-coordinate index has every coordinate norm bounded by the place bound at
transfer cost one. The proof uses the valuation covering hypothesis, imported
admissibility and valuation-to-norm facts, transfer-cost divisibility, and
monotonicity of place bounds. The empty index case is handled separately. The
reduction itself is not proved in this file.

Name warnings. `Admissible4` is a field name with an unexplained suffix.
`local_place_bounds_of_reduction` proves the packaged assembly statement. It does
not prove the reduction the name suggests.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField ArithmeticCore.Complete2

namespace ValuationCoverTransferAssembly

private theorem locally_realizable_of_le_of_cutWeight_le {F : Type} [Field F] (𝒢 : Germ F) {a X L k L' k' : ℕ}
    (h : 𝒢.Admissible4 a X L k) (hL : L ≤ L') (hc : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (small_mono10 (by have := h.2.2.1; omega) le_rfl (size_mono10 hc) hs)⟩

private theorem val_inv_of_ne_zero {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [RationalPoint2.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

private theorem place_bound_mono_of_dvd (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F]
    (w : IndexSet F) {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) : w.bound N ≤ w.bound M := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => M.ne_zero (by rw [hc, h₀, mul_zero])
  have hM : M = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hM, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

private theorem transfer_cost_one_dvd_of_le {S S' : ℕ} (h : S ≤ S') : ((transferCost 1 S : ℕ+) : ℕ) ∣ (transferCost 1 S' : ℕ) := by
  change (1 * (2 ^ S).factorial) ^ S ∣ (1 * (2 ^ S').factorial) ^ S'
  rw [one_mul, one_mul]
  exact (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial
    (Nat.pow_le_pow_right (n := 2) two_pos h)) S).trans (pow_dvd_pow _ h)

private theorem succ_add_fourth_weight_le_fifth (a L : ℕ) : L + 1 + endpointCutWeight a 4 ≤ L + endpointCutWeight a 5 := by
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h₁ : 1 ≤ (1000 * (a + 1)) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h₂ : (1000 * (a + 1)) ^ 4 * 2 ≤ (1000 * (a + 1)) ^ 5 := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  simp only [endpointCutWeight]
  omega

end ValuationCoverTransferAssembly

open ValuationCoverTransferAssembly in
theorem local_place_bounds_of_reduction : ValuationCoverTransferAssembly := by
  intro hL hR hT F _ _ 𝒢 a L q s t hst hq ht hO w
  obtain ⟨i₁, -⟩ := hO ⊤ fun c => ValuationSubring.mem_top _
  rcases isEmpty_or_nonempty (Fin s) with hs | hs
  · exact ⟨i₁, fun j => isEmptyElim j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (𝒢.z.val (t i j))
  have h₀ : 𝒢.Admissible4 a 2 L 0 :=
    locally_realizable_of_le_of_cutWeight_le 𝒢 hst le_rfl (by simp only [endpointCutWeight, pow_zero, pow_one]; omega)
  have h₁ : 𝒢.Admissible4 a 2 (L + 1) 0 :=
    locally_realizable_of_le_of_cutWeight_le 𝒢 hst (by omega) (by simp only [endpointCutWeight, pow_zero, pow_one]; omega)
  have hRVal := fun i => (hR F 𝒢 a 2 L).2.2.2.2.1 (t i (φ i)) h₀ (ht i (φ i)).2
  obtain ⟨i₀, -, hi₀⟩ := hT F Empty (Fin q) 𝒢 a (L + 1) Empty.elim (fun i => (t i (φ i))⁻¹) h₁
    (by simpa using hq) (fun l => l.elim) (fun i => (hRVal i).2)
    (fun O hOMem => by
      obtain ⟨i, hi⟩ := hO O hOMem.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi.2 _)
      calc (1 : _) = O.valuation (t i (φ i) * (t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (ht i (φ i)).1, map_one]
        _ = O.valuation (t i (φ i)) * O.valuation (t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    w 1 (fun l => l.elim)
  have hValNe : 𝒢.z.val (t i₀ (φ i₀)) ≠ 0 := (hRVal i₀).1 (ht i₀ (φ i₀)).1
  have hValInv : 𝒢.z.val (t i₀ (φ i₀))⁻¹ = (𝒢.z.val (t i₀ (φ i₀)))⁻¹ :=
    val_inv_of_ne_zero 𝒢.z (ht i₀ (φ i₀)).2.1 (hRVal i₀).2.1 (ht i₀ (φ i₀)).1
  obtain ⟨-, hLocal, hLocalAux, hNormZeroImpValZero, -⟩ := (hL F).1 w (𝒢.z.val (t i₀ (φ i₀))) 0
  have hpos : 0 < w.norm (𝒢.z.val (t i₀ (φ i₀))) :=
    lt_of_le_of_ne hLocalAux fun h => hValNe (hNormZeroImpValZero.1 h.symm)
  rw [hValInv, hLocal, ← div_eq_mul_inv, one_le_div hpos] at hi₀
  refine ⟨i₀, fun j => (hφ i₀ j).trans (hi₀.trans ?_)⟩
  exact place_bound_mono_of_dvd hL w (transfer_cost_one_dvd_of_le (size_mono10 (succ_add_fourth_weight_le_fifth a L)))

end ArithmeticCore.V.AtlasAssembly
