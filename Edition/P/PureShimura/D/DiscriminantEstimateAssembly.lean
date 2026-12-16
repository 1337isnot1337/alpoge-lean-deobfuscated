/- Reading edition
Converts an integer power inequality into a real root bound and assembles perturbation,
energy, block product, and algebraicity inputs into a further conditional statement.
-/

import P.SpecialPoints.Z.ZilberPinkSpecialClosureStatements
import P.PureShimura.A.AnalyticCurvesInClosedSubsets

set_option autoImplicit false
noncomputable section
open PureShimuraBounds2.F
namespace PureShimura2.negStep.M
open Matrix Complex PureShimura2.Datum2 Metric Filter
open Siegel2 (HasTranscendenceDegreeAtMost partitionEntropy NonzeroScalarProportional)

theorem mul_root_lt_of_pow_lt {s b C n T : ℕ} (exists_injective_family_of_distinct_fibers : 0 < b) (n0 : 0 < n) (h : (b * C * b) ^ n * T < s ^ n) :
    (b : ℝ) * (C * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ))) < s := by
  refine lt_of_pow_lt_pow_left₀ (2 * n) s.cast_nonneg ?_
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have : (b * C) ^ (2 * n) * (b * T ^ 2) ≤ ((b * C * b) ^ n * T) ^ 2 := by
    rw [mul_pow _ T, ← pow_mul', mul_pow _ b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) b))
  exact_mod_cast this.trans_lt ((Nat.pow_lt_pow_left h two_ne_zero).trans_eq (pow_mul' _ _ _).symm)
theorem bound_of_inputs (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (hBlock5 : F.BlockLieProducts) (al : ThetaAlgebraicityFromTorsion) (t0 : SpecialClosureSpec) (t2 : CurveInducesAtypicalStatement) : GaussianFiltrationComplexityBound := by
  rintro D M κ _ θ 𝒯 M0 hMZero B b C δ n ⟨exists_injective_family_of_distinct_fibers, PP, c, pb, re, h⟩ n0 V cut r T S T1 hS hp hj
  classical
  have hV : Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) V := cut.closure_subset2 subset_rfl
  replace t0 := t0 D M κ θ 𝒯 M0 hMZero B
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, NonzeroScalarProportional (θ p) (θ q) → specialClosure D M q ⊆ specialClosure D M p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, mem_of_closed_of_orthogonal (d ▸ (al D M κ θ 𝒯 M0 hMZero B U x (torsionCompat_of_admissible c)).1.1) w b e⟩
  by_contra! hc
  have hOneLeT : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  have b1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 exists_injective_family_of_distinct_fibers
  choose! q cartanForm_map_one complement_mul_add theta_structure_properties using fun p (u : p ∈ S) => show ∃ q, NonzeroScalarProportional (θ p) (θ q) ∧ specialClosure D M q = specialClosure D M p ∧
      ∃ P ∈ PP, D.IntegralChangeOfBasis P c q by
    have a := subset_of_slice hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (orthogonal_symm2 f)), P, d, e⟩
  choose! v hWitness using fun x (u : x ∈ S.image q) => show ∃ v : SquareMatrix D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ P ∈ PP, D.IntegralChangeOfBasis P c x) ∧
      (∀ i j, |(v i j : ℝ)| ≤ b * T ^ 2) ∧ ∃ U N, D.IsAdmissibleExtension U x ∧ D.hFinMod U x = D.sd x ∧ D.IsCellProjection U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, hMulLeftLe⟩ := hS p u
    obtain ⟨P, b1, hPBound⟩ := theta_structure_properties p u
    rw [← complement_mul_add p u] at a2 hMulLeftLe
    obtain ⟨U, c1, c2, hUSpec⟩ := ((t0.2 _ hPBound.1).2.2 N).1 hMulLeftLe
    obtain ⟨v, d1, d2⟩ := (h P b1).1 U _ N hPBound (torsionCompat_of_admissible c1) hUSpec
    exact ⟨v, ⟨mem_of_closed_of_orthogonal hV a1 hPBound.1 (cartanForm_map_one p u), (t0.2 _ hPBound.1).2.1.symm.trans a2, P, b1, hPBound⟩,
      fun i j => (d1 i j).trans (by gcongr), U, N, c1, c2, hUSpec.1, d2⟩
  obtain ⟨P, hP, ha⟩ := Finset.exists_lt_of_sum_lt (s := PP) (f := fun _ => C δ (2 * n) * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ)))
    (g := fun P => (((S.image q).filter (D.IntegralChangeOfBasis P c)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 pb) (by positivity)).trans_lt (mul_root_lt_of_pow_lt exists_injective_family_of_distinct_fibers n0 hc)).trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := cartanForm_map_one p u
        obtain ⟨s', a', b'⟩ := orthogonal_symm2 (cartanForm_map_one p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((hWitness x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', hScaledLe, y, w, hOneLeY, y2, rfl, hCubeAux, hDeltaFourth, hAuxiliary⟩ := (h P hP).2 δ (2 * n) V (by omega) cut _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, hMulLeftLe⟩ := hWitness x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((overflow_le_bucket_capacity D U x (torsionCompat_of_admissible a3)).2.2.2.2.2.2.2.2 N _ hMulLeftLe x a3.1).2 (torsionCompat_of_admissible a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, hMulLeftLe, hSpecTail⟩ := hWitness x' (Finset.mem_filter.1 hScaledLe).1
  have exists_injective_family_of_distinct_fibers : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have b1 := mem_lie_domain_iff_admissible overflow_le_bucket_capacity energyBounds a3 (((overflow_le_bucket_capacity D U _ (torsionCompat_of_admissible a3)).2.2.2.2.2.2.2.2 N _ hSpecTail _ (hOneLeY.2.1 0 exists_injective_family_of_distinct_fibers)).1 (hCubeAux ▸ (hAuxiliary 0 exists_injective_family_of_distinct_fibers).2))
  obtain ⟨W, hWMem, hWBound, hWRest⟩ := t2 D M κ θ 𝒯 M0 hMZero B V U N _ y w hV hOneLeY y2 hDeltaFourth hCubeAux hSpecTail (((hBlock5 D U _).1 a3).1 _ b1)
    (((energyBounds D U _ (torsionCompat_of_admissible a3)).1 _ b1).2.trans (hMulLeftLe.trans (a1.2.1.trans (hWitness _ x1).1.2.1.symm))) hAuxiliary
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at hWBound hWRest
  exact hj p u ⟨W, hWMem, mem_of_closed_of_orthogonal hWMem.1 hWBound (subset_of_slice hV (hS p u).1) (orthogonal_symm2 (cartanForm_map_one p u)), complement_mul_add p u ▸ hWRest⟩

end PureShimura2.negStep.M
