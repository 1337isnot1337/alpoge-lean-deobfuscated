/- Reading edition
Establishes local unit and prime restriction facts and derives conditions on conjugate
coordinate tuples in the compositum of two embedded number fields.
-/

import Mathlib
import P.AdditionalResults.P.PrimeSumsOverEmbeddingComposita
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.L.LocalLegendreTorsionDefinitions
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.L.LegendreTorsionGoodReduction
import P.AdditionalResults.A.AdicTaylorComparisonForTorsionPoints
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree
import P.AdditionalResults.J.JointHeightAndAdicAbsoluteValues
import P.AdditionalResults.R.RadicalFormulaAndWittHenselDescent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.PrimeSumReduction

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem adic_abs_int_eq_one_of_not_dvd {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (hAux3 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.adicAbs2 w (m : F) = 1 := by
  obtain ⟨_, _, _, hAFour, hProductBound5, _⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties F w
  refine le_antisymm (hAFour m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((hProductBound5 p hp hAux3).2 m).mp ((hAFour m).2.mpr hlt)

theorem prime_mem_of_adic_abs_restriction {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.adicAbs2 w (φ x) = Core.adicAbs2 w0 x ^ c) (p : ℕ) (hAux3 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ w0.asIdeal := by
  obtain ⟨_, _, _, hAFour, _, _⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties F w
  obtain ⟨_, _, _, hBSq, _, _⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties E w0
  have h1 : Core.adicAbs2 w (p : F) < 1 := by
    have := ((hAFour (p : ℤ)).2).mp (by simpa using hAux3)
    simpa using this
  have h2 : Core.adicAbs2 w0 (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra hControl4
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hControl4)))
  have := ((hBSq (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem conjugate_coordinate_local_conditions (hPD : G.ExistsBelowPlace)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (hyPos : Fin 5 → E) (lL x1 theta_mem_projective_cone : L) (h : (CellSide lL).toAffine.Nonsingular x1 theta_mem_projective_cone)
    (N : ℕ) (hN : 5 ≤ N) (hValEq : addOrderOf (Point.some x1 theta_mem_projective_cone h) = N)
    (hy : ∀ i, ι (hyPos i) = isVector_sum_elim lL (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)) i)
    (p : ℕ) (hp : p.Prime) (hSixBound5 : ¬ p ∣ 6 * N) (CombinedMaskIndex : ℕ) (hMp : CombinedMaskIndex < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (hAux3 : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : IsNearInteger w lL (s lL)) (hBounds2 : ∀ a : L, Core.adicAbs2 w a ≤ 1 → Core.adicAbs2 w (s a - a) < 1) :
    ∃ w0 : HeightOneSpectrum (𝓞 (AuxVar2 ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (AuxVar2 ι ((s : L →+* L).comp ι))) ∈ w0.asIdeal ∧
      Real.log p ≤ Real.log (Core.adicAbs2 w0 (AuxVar2.right ι ((s : L →+* L).comp ι) (hyPos 0) -
        AuxVar2.left ι ((s : L →+* L).comp ι) (hyPos 0)))⁻¹ ∧
      ∀ k ≤ CombinedMaskIndex, Core.WittConstruction w0 (fun i => AuxVar2.left ι ((s : L →+* L).comp ι) (hyPos i))
        (fun i => AuxVar2.right ι ((s : L →+* L).comp ι) (hyPos i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 theta_mem_projective_cone h
  have hOrder4 : addOrderOf (Point.some (φ x1) (φ theta_mem_projective_cone) h') = N := by
    rw [← hm', addOrderOf_injective m hm, hValEq]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hValEq]; omega)
  have hvs : ∀ i, isVector_sum_elim (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ theta_mem_projective_cone) h')) i =
      φ (isVector_sum_elim lL (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)) i) := by
    intro i
    have := (CyclicIsogenyBounds.F.subgroup_data_map_compatibility L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have hSixDvd : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ h6 =>
    hSixBound5 (by exact_mod_cast h6)
  have hTwoPowBound : Core.adicAbs2 w (2 * (N : L)) = 1 := by
    have := adic_abs_int_eq_one_of_not_dvd w p hp hAux3 (2 * N) (fun hd => hSixBound5 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.adicAbs2 w 3 = 1 := by
    have := adic_abs_int_eq_one_of_not_dvd w p hp hAux3 3 (fun hd => hSixBound5 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ CombinedMaskIndex, Core.adicAbs2 w (k.factorial : L) = 1 := by
    intro k hk
    have := adic_abs_int_eq_one_of_not_dvd w p hp hAux3 (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.adicAbs2 w lL = 1 := hcong.2.1
  have h1l : Core.adicAbs2 w (1 - lL) = 1 := hcong.2.2.1
  have hsAux7 : Core.adicAbs2 w (φ lL) = 1 := adic_abs_eq_one_of_sub_lt_one w hl (hcong.2.2.2 : Core.adicAbs2 w (φ lL - lL) < 1)
  have hCoreOne : Core.adicAbs2 w (1 - s lL) = 1 := by
    refine adic_abs_eq_one_of_sub_lt_one w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, adic_abs_neg]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties L w
  have hint := CyclicIsogenyBounds.C.torsion_coordinates_integral2 L O lL N (by omega) ((hO _).2.mpr hTwoPowBound) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 theta_mem_projective_cone h) (by rw [← hValEq]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.adicAbs2 w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.adicAbs2 w theta_mem_projective_cone ≤ 1 := (hO theta_mem_projective_cone).1.mp hint.2
  have hCore2 : ∀ k ≤ CombinedMaskIndex, Core.WittConstruction w (isVector_sum_elim lL (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)))
      (isVector_sum_elim (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ theta_mem_projective_cone) h'))) k := fun k hk =>
    CyclicIsogenyBounds.L.gram_bounds L w N k lL x1 theta_mem_projective_cone (φ lL) (φ x1) (φ theta_mem_projective_cone) h h' hN hValEq hOrder4 hTwoPowBound h3 (hfac k hk)
      hl h1l hsAux7 hCoreOne (hBounds2 x1 hx1) (hBounds2 theta_mem_projective_cone hy1) hs'
  obtain ⟨w0, c, hc, hwc⟩ := hPD (AuxVar2 ι τ) L (algebraMap (AuxVar2 ι τ) L) w
  have point_count_hypotheses_is_formula : (fun i => algebraMap (AuxVar2 ι τ) L (AuxVar2.left ι τ (hyPos i))) =
      isVector_sum_elim lL (AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)) := funext hy
  have hTransfer7 : (fun i => algebraMap (AuxVar2 ι τ) L (AuxVar2.right ι τ (hyPos i))) =
      isVector_sum_elim (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ theta_mem_projective_cone) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have hT0 : ∀ k ≤ CombinedMaskIndex, Core.WittConstruction w0 (fun i => AuxVar2.left ι τ (hyPos i)) (fun i => AuxVar2.right ι τ (hyPos i)) k :=
    fun k hk => CyclicIsogenyBounds.G.witt_hensel_descent (AuxVar2 ι τ) L (algebraMap (AuxVar2 ι τ) L) w w0 c hc hwc _ _ k
      (by rw [point_count_hypotheses_is_formula, hTransfer7]; exact hCore2 k hk)
  have hmem := prime_mem_of_adic_abs_restriction (algebraMap (AuxVar2 ι τ) L) w w0 c hc hwc p hAux3
  refine ⟨w0, hmem, ?_, hT0⟩
  set t := AuxVar2.right ι τ (hyPos 0) - AuxVar2.left ι τ (hyPos 0) with ht
  have hlt : Core.adicAbs2 w0 t < 1 := (hT0 0 (Nat.zero_le _)).2.2.1
  have hyNeZero2 : ι (hyPos 0) = lL := by rw [hy 0]; rfl
  have hPos12 : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (AuxVar2 ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (AuxVar2 ι τ) L (AuxVar2.right ι τ (hyPos 0)) = s lL := by
      rw [← hyNeZero2]; rfl
    have e2 : algebraMap (AuxVar2 ι τ) L (AuxVar2.left ι τ (hyPos 0)) = lL := hyNeZero2
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, hProbBound, _, hBBound7, _⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties (AuxVar2 ι τ) w0
  have hNotDvd := (hBBound7 p hp hmem).1
  have htReal2 := hProbBound t hlt
  have hpos : 0 < Core.adicAbs2 w0 t := AbsoluteValue.pos _ hPos12
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hUpper7 : (Ideal.absNorm w0.asIdeal : ℝ) ≤ (Core.adicAbs2 w0 t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact htReal2
  exact Real.log_le_log hp0 (hNotDvd.trans hUpper7)

end

end CyclicIsogenyBounds.F.PrimeSumReduction
