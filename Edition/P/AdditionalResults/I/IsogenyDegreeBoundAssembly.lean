/- Reading edition
Shows the auxiliary height bound function is monotone in its degree argument when cast to
the reals, then proves that isogeny degrees between non-CM points in a number field are
bounded by a degree-dependent constant.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.S.StableCyclicSubgroupFromGaloisOrbit
import P.AdditionalResults.N.NonCMNoExtraEndomorphismsInstance
import P.AdditionalResults.L.LatticeDivisibilityAndGaloisCyclicity
import P.AdditionalResults.L.LegendreCurveJInvariantAndNonCM
import P.AdditionalResults.C.CyclicSubgroupOrderHeightBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Iterate3

noncomputable section

theorem bound_cast_mono {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (CyclicIsogenyBounds.isogenyBoundFactor A B m : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B n : ℝ) := by
  unfold CyclicIsogenyBounds.isogenyBoundFactor
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem isogeny_degree_bound_proof : ModularUnlikelyIntersections.G.NumberFieldIsogenyDegreeBound := by
  intro A B hA hU F hF x y N hx hy hXYRel hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNNeZero : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hLowerBound, hLamBound, hlj, F', hFinrank, hFieldAux, hFieldFinite, hDegreeBound⟩ := ModularUnlikelyIntersections.G.legendre_param_statement_holds F hF (jScaled τ) hx
  obtain ⟨L, -, hc⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_period_realization l hLowerBound hLamBound
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : ModularUnlikelyIntersections.P.periodJInvariant (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ) = jScaled τ := by
    rw [ModularUnlikelyIntersections.G.ZeroEstimate.jOfLattice_periodPair, div_one, ModularUnlikelyIntersections.jComplex_coe]
  have hLImage : ModularUnlikelyIntersections.P.periodJInvariant L = jScaled τ := (ModularUnlikelyIntersections.J.latticeJ_properties_holds.2.1 L l hc).trans hlj
  obtain ⟨s, hs, hsSpec⟩ := ModularUnlikelyIntersections.J.latticeJ_properties_holds.2.2 _ L (hj0.trans hLImage.symm)
  have hMemLatticeIff : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ).lattice : Set ℂ) := by
      rw [hsSpec]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s hNNeZero
  have hNMem : (N : ℂ) * (s / N) ∈ L.lattice := (hMemLatticeIff _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hNMinimal : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk hMemLattice
    obtain ⟨m, n, e⟩ := (hMemLatticeIff _).1 hMemLattice
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have hTauLinEqZero : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := ModularUnlikelyIntersections.J.WeierstrassLattices.int_comb_eq_zero τ hTauLinEqZero
    have hk' : (k : ℤ) = N * m := by linarith
    have hNPosInt : (0 : ℤ) < N := by exact_mod_cast hN
    have hKPosInt : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent.exists_lattice_adjoin_torsion L (s / N) N hN hNMem
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have hLatticeEqLPrime : (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (hMemLatticeIff _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (hMemLatticeIff _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have hJInvEq : ModularUnlikelyIntersections.P.periodJInvariant L' = jScaled τ' := by
    rw [← ModularUnlikelyIntersections.G.ZeroEstimate.jOfLattice_eq_of_lattice_eq _ _ hLatticeEqLPrime, ModularUnlikelyIntersections.G.ZeroEstimate.jOfLattice_periodPair, hq, ModularUnlikelyIntersections.jComplex_coe]
  have hNoCM : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra hNonzero
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact hNonzero ⟨n, rfl⟩
    exact hXYRel (hLImage ▸ (ModularUnlikelyIntersections.J.cm_iff_extra_endomorphism_spec _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := ModularUnlikelyIntersections.G.Iterate3.galois_invariance_of_period_relation ModularUnlikelyIntersections.G.isogeny_coefficients_conjugate_holds F' l hFieldAux L hc hNoCM (s / N) N hN hNMem L' hL'
    (by rw [hJInvEq]; exact hFinrank hy)
  have hao : addOrderOf (uniformizedPoint L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(ModularUnlikelyIntersections.G.ZeroEstimate.uniformization_nat_mul l L hc _ N).1 hNMem,
      fun m hm hm0 h => ?_⟩
    exact absurd (hNMinimal m hm0 ((ModularUnlikelyIntersections.G.ZeroEstimate.uniformization_nat_mul l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, hFieldAux⟩
  have hst : CyclicIsogenyBounds.HasStableCyclicSubgroup (CyclicIsogenyBounds.legendreCurveAt lF) N :=
    ModularUnlikelyIntersections.G.stable_cyclic_statement_holds F' hFieldFinite lF hLowerBound hLamBound (uniformizedPoint L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have hJInvLF : (CyclicIsogenyBounds.legendreCurveAt (lF : ℂ)).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt (lF : ℂ)).Δ = jScaled τ := hlj
  have hno : HasNoExtraEndomorphisms (CyclicIsogenyBounds.legendreCurveAt lF) := ModularUnlikelyIntersections.G.non_cm_no_extra_endomorphisms F' hFieldFinite lF (by rw [hJInvLF]; exact hXYRel)
  have : NumberField F' := {}
  have hΔ : (CyclicIsogenyBounds.legendreCurveAt lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, ModularUnlikelyIntersections.G.Iterate3.cellSide_map, (legendre_c4_discriminant _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 hLamBound
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hLowerBound)) (pow_ne_zero _ this) e
  have : (CyclicIsogenyBounds.legendreCurveAt lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := ModularUnlikelyIntersections.G.cyclic_uniform_statement_holds A B hA hU F' (CyclicIsogenyBounds.legendreCurveAt lF) N hno hst
  refine htop.trans ?_
  unfold boundConstant
  have hk := bound_cast_mono (by linarith : (0 : ℝ) ≤ A) B hDegreeBound
  have h0 : (0 : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have hConstNonneg4 : (0 : ℝ) ≤ CyclicIsogenyBounds.isogenyHeightExponent := by unfold CyclicIsogenyBounds.isogenyHeightExponent; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (CyclicIsogenyBounds.k1_2 + 2)
  have h2 : 2 * CyclicIsogenyBounds.isogenyHeightExponent * (CyclicIsogenyBounds.isogenyBoundFactor A B (Module.finrank ℚ F') : ℝ) ^ (CyclicIsogenyBounds.k1_2 + 2) ≤
      2 * CyclicIsogenyBounds.isogenyHeightExponent * (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ F) : ℝ) ^ (CyclicIsogenyBounds.k1_2 + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * CyclicIsogenyBounds.isogenyHeightExponent)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end ModularUnlikelyIntersections.G.Iterate3

namespace ModularUnlikelyIntersections.G

theorem isogeny_degree_bound_statement : NumberFieldIsogenyDegreeBound := Iterate3.isogeny_degree_bound_proof

end ModularUnlikelyIntersections.G
