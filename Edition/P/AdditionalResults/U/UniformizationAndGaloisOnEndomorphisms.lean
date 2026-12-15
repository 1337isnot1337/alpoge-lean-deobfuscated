/- Reading edition
Shows the uniformization map from ℂ to a Legendre curve is a surjective additive map with
kernel the lattice, introduces scaled lattices, and proves Galois conjugates of
endomorphism-torsion points stay in their cyclic span.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.W.WeierstrassInvariantsDetermineLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Bounds20

open WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U

noncomputable section

theorem latticePoint_addHom_props (l : ℂ) (L : PeriodPair) (h : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) :
    (∀ a b : ℂ, uniformizedPoint L l (a + b) = uniformizedPoint L l a + uniformizedPoint L l b) ∧
      (∀ z : ℂ, uniformizedPoint L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (uniformizedPoint L l) :=
  CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective l L h

theorem uniformization_int_mul (l : ℂ) (L : PeriodPair) (h : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) (k : ℤ)
    (z : ℂ) : uniformizedPoint L l ((k : ℂ) * z) = k • uniformizedPoint L l z := by
  have := map_zsmul (CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformizationAddHom l L (latticePoint_addHom_props l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem uniformization_nat_mul (l : ℂ) (L : PeriodPair) (h : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) (n : ℕ)
    (z : ℂ) : uniformizedPoint L l ((n : ℂ) * z) = n • uniformizedPoint L l z := by
  have := uniformization_int_mul l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem cast_uniformization {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (CyclicIsogenyBounds.legendreCurveAt m).toAffine.Point) h) (uniformizedPoint L m z) = uniformizedPoint L l z := by
  subst h
  rfl

theorem galoisAction_eq_latticePoint (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (CyclicIsogenyBounds.legendreCurveAt l).toAffine.Point) (w'' : ℂ) (hP : mapAffinePoints σ l P = uniformizedPoint L (σ l) w'') :
    pointConjFixed σ l h P = uniformizedPoint L l w'' := by
  unfold pointConjFixed
  rw [hP]
  exact cast_uniformization h L w''

theorem exists_pos_nat_mul_mem (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem exists_pos_nat_of_endo_mul_mem (L : PeriodPair) (β : ℂ) (hBetaNe4 : β ≠ 0)
    (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hBetaAux7 _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hBetaAux7 _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.first_period_ne_zero2 L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have hBetaMulBetaMem : β * (β * w) ∈ L.lattice := hBetaAux7 _ hw
    have := sub_mem hm1 hBetaMulBetaMem
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases hnNonneg : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [hnNonneg] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e hBetaNe4
      · exact sub_eq_zero.mp e
    refine exists_pos_nat_mul_mem L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply hBetaNe4
    rw [hb, h0]
    simp
  · exact exists_pos_nat_mul_mem L w _ hnNonneg hn

def scale16 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem mem_scaleLattice_iff (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (scale16 L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [scale16]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [scale16]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem period_invariants_eq (l : ℂ) (L : PeriodPair) (h : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) :
    L.g₂ = 4 * (CyclicIsogenyBounds.legendreA2Coeff l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (CyclicIsogenyBounds.legendreA2Coeff l ^ 3 / 27 - L.g₂ * CyclicIsogenyBounds.legendreA2Coeff l / 12) := by
  have e := CyclicIsogenyBounds.PeriodMethod.U.shifted_curve_eq_legendre_curve L l h
  have hAFourEq := congrArg WeierstrassCurve.a₄ e
  have hASixEq := congrArg WeierstrassCurve.a₆ e
  simp only [CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve, CyclicIsogenyBounds.legendreCurveAt] at hAFourEq hASixEq
  constructor
  · linear_combination (-4) * hAFourEq
  · linear_combination (-4) * hASixEq

theorem galois_fixes_g2_g3 (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := period_invariants_eq l L h
  have ha : σ (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.legendreA2Coeff l := by
    simp [CyclicIsogenyBounds.legendreA2Coeff, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem invariants_eq_of_lattice_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.eisenstein_congr L L' h 4, CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.eisenstein_congr L L' h 6]
  exact ⟨rfl, rfl⟩

theorem galois_cyclic_of_endomorphism (hG : IsogenyCoefficientsConjugate) : EndomorphismKernelStable := by
  intro F l β hl hBetaMem hBetaNe4 L hLatticeSpec hBetaAux7 w hw σ hF
  have hSigmaFixL : σ l = l := hF l hl
  have hSigmaFixBeta : σ β = β := hF β hBetaMem
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, hNMulWMem⟩ := exists_pos_nat_of_endo_mul_mem L β hBetaNe4 hBetaAux7 w hbw
  obtain ⟨L', hL'⟩ := CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent.exists_lattice_adjoin_torsion L w N hN hNMulWMem
  have hSigmaPeriodValue : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff (σ l)) = CyclicIsogenyBounds.f (σ l) := by rw [hSigmaFixL]; exact hLatticeSpec
  obtain ⟨-, hKerEq2, -⟩ := latticePoint_addHom_props l L hLatticeSpec
  obtain ⟨-, hSigmaKerEq, hSigmaEvalSurj⟩ := latticePoint_addHom_props (σ l) L hSigmaPeriodValue
  obtain ⟨w'', hw''⟩ := hSigmaEvalSurj (mapAffinePoints σ l (uniformizedPoint L l w))
  have hNMulLiftMem : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← hSigmaKerEq, uniformization_nat_mul (σ l) L hSigmaPeriodValue N w'', hw'', ← map_nsmul, ← uniformization_nat_mul l L hLatticeSpec N w,
      (hKerEq2 _).2 hNMulWMem, map_zero]
  obtain ⟨L'', hSpanSpec⟩ := CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent.exists_lattice_adjoin_torsion L w'' N hN hNMulLiftMem
  obtain ⟨e2, hConjugateSpec⟩ := hG σ l L L hLatticeSpec hSigmaPeriodValue w N hN hNMulWMem L' hL' w'' hw'' L'' hSpanSpec
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero hBetaNe4
  have hLatticeEqScaled : L'.lattice = (scale16 L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, mem_scaleLattice_iff, inv_inv, ← hw z]
  obtain ⟨f2, hLatticeEquivSpec⟩ := invariants_eq_of_lattice_eq L' _ hLatticeEqScaled
  obtain ⟨s2, hScalingSpec⟩ := CyclicIsogenyBounds.PeriodMethod.period_invariant_scaling L (scale16 L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, hSigmaTransport⟩ := galois_fixes_g2_g3 σ l hSigmaFixL L hLatticeSpec
  have hLatticeEq : L''.lattice = L'.lattice := by
    refine ModularUnlikelyIntersections.J.invariants_determine_lattice L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, hSigmaFixBeta, t2]
    · rw [hConjugateSpec, hLatticeEquivSpec, hScalingSpec, map_mul, map_pow, map_inv₀, map_inv₀, hSigmaFixBeta, hSigmaTransport]
  have hMemLattice : w'' ∈ L'.lattice := by
    rw [← hLatticeEq]
    exact (hSpanSpec w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 hMemLattice
  rw [galoisAction_eq_latticePoint σ l (hF l hl) L (uniformizedPoint L l w) w'' hw''.symm]
  obtain ⟨hEvalSpec, -, -⟩ := latticePoint_addHom_props l L hLatticeSpec
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, hEvalSpec, uniformization_int_mul l L hLatticeSpec, (hKerEq2 _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end ModularUnlikelyIntersections.G.Bounds20

namespace ModularUnlikelyIntersections.G

theorem galois_cyclic_statement_holds (hG : IsogenyCoefficientsConjugate) : EndomorphismKernelStable := Bounds20.galois_cyclic_of_endomorphism hG

end ModularUnlikelyIntersections.G
