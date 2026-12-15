/- Reading edition
Compares local heights of generic fibers taken along two arithmetic progressions of
parameters at a volume-zero point, first in aggregate and then extracting a single pair of
indices realizing the bound.
-/

module
public import P.ZeroEstimates.P.ProgressionHeightSumBound
public import P.ZeroEstimates.S.SaturatedFamiliesAsSlopeData
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.S.SaturatedFiltrationApproximation
public import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽}

theorem sum_fiber_height_le_sum_shift_add (v : IndexSet (M.Sub Unit)) (ib : DimensionRealization M v.T)
    (hib : ∀ S : M.Sub Unit, ib.placeImage S = v.placeImage S) {P : ℕ} (hP : P.Prime) (hPadicScaling : v.T.isPadicScaling P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toMeasuredLattice.X) (hx : v.volume3 x = 0) {φ : ℝ} (hxb : v.T.Bounded2 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : SaturatedFiltration M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.eval2 (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.eval2 (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.degree4) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have hHeightZero : v.T.toMeasuredLattice.volume3 x.pt.1 = 0 := hx
  have hStepFiber : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.eval2 p).step a = (h.step a).eval2 p := fun p a =>
    IsFiltration.toFiltration_step _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.eval2 p).step).Finite := fun p =>
    (h.fin.image fun B => B.eval2 p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (hStepFiber p a).symm⟩)
  have hHeightBotZero : v.T.heightAt (v.placeImage ⊥) x.pt.1 = 0 := by
    rw [IndexSet.lift_bot]
    exact Closed2.heightAt_bot hxL
  have hHeightTopZero : v.T.heightAt (v.placeImage ⊤) x.pt.1 = 0 := by
    rw [IndexSet.lift_top2]
    have h4 := Closed2.heightAt_origin_pow (ι := Unit) hxL
    rw [Closed2.pow_unit] at h4
    rw [h4, hHeightZero]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.heightAt (v.placeImage ((h.eval2 p).step a)) x.pt.1 :=
    fun p => by
      have h5 := FiltrationCost.integrable_centered_step_of_finite (f := fun S => v.T.heightAt (v.placeImage S) x.pt.1) hHeightBotZero (hfin p)
      simpa [hHeightTopZero] using h5
  have hbIntegral : ∀ p : 𝔽 × 𝔽, v.b (h.eval2 p) x = ∫ a, v.T.heightAt (v.placeImage ((h.eval2 p).step a)) x.pt.1 := fun p =>
    v.busemann_eq_integral _ (hfin p) x hx
  have hSumLe : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.heightAt (v.placeImage ((h.eval2 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.heightAt (v.placeImage ((h.eval2 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).degree4 := by
    intro a
    obtain ⟨G, -, hGf, -, hGSpec⟩ := exists_slope_data_of_finite_degree (h.step a) (h.deg a)
    have hMain := sum_heightAt_fiber_le_shift_add ib G hP hPadicScaling hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, hGSpec] at hMain
    simp only [hStepFiber]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).degree4) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).degree4 := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (LocalModels.StepIntegrability.integrable_step_degree h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => hSumLe a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.eval2 (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.heightAt (v.placeImage ((h.eval2 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => hbIntegral _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.eval2 (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.heightAt (v.placeImage ((h.eval2 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => hbIntegral _
  have hDegreeEq : h.degree4 = ∫ a, (h.step a).degree4 := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.degree4) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).degree4 := by rw [hDegreeEq]; ring
  rw [e0, e1]
  linarith

theorem exists_fiber_height_le_shift_add (v : IndexSet (M.Sub Unit)) (ib : DimensionRealization M v.T)
    (hib : ∀ S : M.Sub Unit, ib.placeImage S = v.placeImage S) {P : ℕ} (hP : P.Prime) (hPadicScaling : v.T.isPadicScaling P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toMeasuredLattice.X) (hx : v.volume3 x = 0) {φ : ℝ} (hxb : v.T.Bounded2 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : SaturatedFiltration M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.eval2 (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.eval2 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.degree4 := by
  classical
  have hs := sum_fiber_height_le_sum_shift_add v ib hib hP hPadicScaling hK x hx hxb hφ h v₀ v₁
  have hRangeNonempty : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, hj0Mem, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.eval2 (((v₀ + P * j : ℤ) : 𝔽), 1)) x) hRangeNonempty
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.eval2 (((v₁ + P * j : ℤ) : 𝔽), 1)) x) hRangeNonempty
  refine ⟨j₀, Finset.mem_range.1 hj0Mem, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have hCardNsmulLe := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hCardNsmulLe l1
  have hTwoPowPos : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc hTwoPowPos
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.eval2 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.degree4) =
      2 ^ (K - 1) * v.b (h.eval2 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.degree4) :=
    mul_add _ _ _
  linarith

end ZeroEstimates.Field.SlopeEstimates
