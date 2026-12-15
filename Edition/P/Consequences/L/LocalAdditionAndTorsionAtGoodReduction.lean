/- Reading edition
Estimates the error in linearising addition near zero and excludes nonzero torsion in the
reduction kernel when the annihilating integer is a valuation unit.
-/

module
public import P.Consequences.I.IntegralPointsAndReductionKernel
public import P.Consequences.V.ValuationBoundsForMixedDifferences

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace localGroupLawEstimate
variable {S : ProductCompatibility} {O : ValuationSubring S.E}

theorem eq_of_has_of_coord_eq_one2 {p : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.Has2 x)
    (hy : p.Has2 y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.exists_finite_approx_smul hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem mem_of_close_to_integral {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def normalizedDifference (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem has_normalized_difference {p q : S.G.RationalPoint2 S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.Has2 a) (hq : q.Has2 w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).Has2 (normalizedDifference j o a w) ∧ normalizedDifference j o a w o = 1 := by
  refine ⟨?_, by simp [normalizedDifference, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : normalizedDifference j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [normalizedDifference, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem normalized_difference_mixed_bound (hO : S.IntegralGroupLaw O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' : O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (hYClose2 : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (normalizedDifference j o x y l, normalizedDifference j o x y₀ l, normalizedDifference j o x₀ y l, normalizedDifference j o x₀ y₀ l) ∈
      mixedDifferenceSubring O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := aeval_mem_mixed_difference_subring (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx hYClose2
  refine ⟨fun l => ?_, valuations_eq_one_of_last_eq_one hγ hγ' hB hc⟩
  have hA := aeval_mem_mixed_difference_subring (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx hYClose2
  convert Subring.mul_mem _ hA (inv_mem_mixed_difference_subring hγ hγ' hB hc) using 1
  simp [normalizedDifference, div_eq_mul_inv]

theorem addition_error_le_product (hO : S.IntegralGroupLaw O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.InChart2 o e)
    (h0 : (0 : S.G.RationalPoint2 S.E).Has2 e) (hEMem13 : ∀ l, e l ∈ O) {p q : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.Has2 x) (hq : q.Has2 y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (hYNearE : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).Has2 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.isNormalizedIntegral O e := ⟨hEMem13, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have hDiffEq := integralReductionSubgroups.has_difference_of_integral_law h0 h0 hj
    rw [sub_zero] at hDiffEq
    obtain ⟨u, -, hLawFunEq⟩ := h0.exists_finite_approx_smul hDiffEq
    have hLawEvalEq : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun hLawFunEq o
    obtain ⟨hJMem, o₁, -, ho₁⟩ := hj
    have hValLawOne : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun hLawFunEq o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hJMem o)) ?_
    rw [hLawEvalEq]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, hValLawOne]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hEMem13 o₁))
  have hIntegral := mem_of_close_to_integral hEMem13 hγ hxe
  have hYMem35 := mem_of_close_to_integral hEMem13 hγ' hYNearE
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have hNormDiffFixed : normalizedDifference j o e e = e := by
    obtain ⟨h, h1⟩ := has_normalized_difference h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact eq_of_has_of_coord_eq_one2 h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := normalized_difference_mixed_bound hO hγ hγ' hEMem13 hEMem13 hYMem35 hEMem13 hee hYNearE hc
  obtain ⟨hn, hno⟩ := has_normalized_difference (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := normalizedDifference j o e y
  have hValClose : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [hNormDiffFixed] at h
  have hIntegralAlt := mem_of_close_to_integral hEMem13 hγ' hValClose
  obtain ⟨hQ, hd, hd', hdBound⟩ := normalized_difference_mixed_bound hO hγ hγ' hIntegral hEMem13 hIntegralAlt hEMem13 hxe hValClose hc
  obtain ⟨hz, hZLaw⟩ := has_normalized_difference (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', hXOne2⟩ := has_normalized_difference (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨hNormDiffAux, hNormDiffEq⟩ := has_normalized_difference (j := j) (o := o) h0 hn (fun h => by simp [h] at hdBound)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at hNormDiffAux
  have hNormDiffX : normalizedDifference j o x e = x := eq_of_has_of_coord_eq_one2 hx' hp hXOne2 hxo
  have hLiftEq : normalizedDifference j o e y' = y := eq_of_has_of_coord_eq_one2 hNormDiffAux hq hNormDiffEq hyo
  refine ⟨_, hz, hZLaw, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [hNormDiffX, hLiftEq, hNormDiffFixed] at h

theorem eq_zero_of_unit_smul_eq_zero (hO : S.IntegralGroupLaw O) {u : S.G.RationalPoint2 S.E} {m : ℕ} (hu : S.reducesTo2 O u 0)
    (hm : O.valuation (m : S.E) = 1) (hSmulZero3 : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨hYMem35, o, ho, hyo⟩ := integralReductionSubgroups.integral_rep_of_congruent hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have hXNe : x o ≠ 0 := fun h => by simp [h] at hxo
  have hYNe : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with heDef2
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with hXDef7
  have h0 : (0 : S.G.RationalPoint2 S.E).Has2 e := hy.smul (inv_ne_zero hYNe)
  have hu : u.Has2 x' := hx.smul (inv_ne_zero hXNe)
  have hEOne : e o = 1 := by simp [heDef2, hYNe]
  have hXOne2 : x' o = 1 := by simp [hXDef7, hXNe]
  have he : S.ω.InChart2 o e := ⟨ho, hEOne, importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous h0⟩
  have hEMem13 : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [heDef2, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (hYMem35 l)
  have hCloseLt : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [hXDef7, heDef2, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hYMem35 l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with hGamma8
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => hCloseLt l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have hGammaSq : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).Has2 z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, hEOne, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, hZLaw, hZEq16, hClose⟩ := ih
      obtain ⟨z', hz', hNormalized, hFiberEq⟩ := addition_error_le_product hO he h0 hEMem13 hz hu hZLaw hXOne2 hγ hγ hZEq16 hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (hFiberEq l) (hClose l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', hNormalized, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans hGammaSq) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, hZLaw, -, hStepClose⟩ := step m
  rw [hSmulZero3] at hz
  have hZEq16 : z = e := eq_of_has_of_coord_eq_one2 hz h0 hZLaw hEOne
  have hCloseSq : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := hStepClose l
    rwa [hZEq16, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have hGammaZero : γ = 0 := by
    by_contra hNonzero
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => hCloseSq l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ hNonzero, mul_assoc, mul_inv_cancel₀ hNonzero, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have hEqE : x' = e := funext fun l => by
    have h := hle l
    rw [hGammaZero] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [hEqE] at hu
  exact hu.ext h0

end localGroupLawEstimate

open localGroupLawEstimate in
theorem local_addition_and_torsion : localGroupLawEstimate := fun _ _ hO =>
  ⟨fun _ _ he h0 hEMem13 _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe hYNearE => addition_error_le_product hO he h0 hEMem13 hp hq hxo hyo hγ hγ' hxe hYNearE,
    fun _ _ hu hm hSmulZero3 => eq_zero_of_unit_smul_eq_zero hO hu hm hSmulZero3⟩

end ArithmeticResults.LogCotangent2
