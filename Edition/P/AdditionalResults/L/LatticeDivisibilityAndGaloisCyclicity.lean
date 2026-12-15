/- Reading edition
Shows that integer multiples stay in a period lattice and that coordinates of lattice
points divided by p must be divisible by p. Deduces that cyclic superlattices of index one
force trivial divisors and assembles a Galois cyclicity statement.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.L.LatticeJInvariantProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Iterate3

noncomputable section

open CyclicIsogenyBounds.PeriodMethod.U in
theorem int_mul_mem_lattice2 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem int_period_relation_eq_zero (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem prime_dvd_coords_of_div_mem (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := int_period_relation_eq_zero L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem not_prime_div_sublattice (L M : PeriodPair) (v : ℂ) (hM : ModularUnlikelyIntersections.G.IsCyclicExtension L M v) (p : ℕ) (hp : p.Prime)
    (hsub : ∀ z ∈ L.lattice, z / p ∈ M.lattice) : False := by
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := (hM _).1 (hsub _ L.ω₁_mem_lattice)
  obtain ⟨b, hb⟩ := (hM _).1 (hsub _ L.ω₂_mem_lattice)
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h; have := Int.eq_one_of_dvd_one (by positivity) h; norm_cast at this; exact hp.one_lt.ne' this
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      simpa using ha
    exact hp1 (prime_dvd_coords_of_div_mem L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with hgDef
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set ratio := b / g
  have hz := L.lattice.sub_mem (int_mul_mem_lattice2 L ratio ha) (int_mul_mem_lattice2 L a0 hb)
  have hz' : ((ratio : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (ratio : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((ratio : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := prime_dvd_coords_of_div_mem L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem cast_latticePoint_eq (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (CyclicIsogenyBounds.legendreCurveAt m).toAffine.Point) h) (ModularUnlikelyIntersections.G.uniformizedPoint L m z) =
      ModularUnlikelyIntersections.G.uniformizedPoint L l z := by
  subst h; rfl

theorem latticePoint_zsmul2 (l : ℂ) (L : PeriodPair) (hRoots12 : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) (k : ℤ)
    (z : ℂ) : ModularUnlikelyIntersections.G.uniformizedPoint L l ((k : ℂ) * z) = k • ModularUnlikelyIntersections.G.uniformizedPoint L l z := by
  obtain ⟨logHeight_add_le_add, -, -⟩ := CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective l L hRoots12
  have := map_zsmul (CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformizationAddHom l L logHeight_add_le_add) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem natAbs_eq_one_of_div_sublattice (L M : PeriodPair) (v : ℂ) (hM : ModularUnlikelyIntersections.G.IsCyclicExtension L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra hNonzero
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime hNonzero
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine not_prime_div_sublattice L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hkNe : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact int_mul_mem_lattice2 M _ (hsub z hz)

theorem galois_invariance_of_period_relation (hGSpec4 : ModularUnlikelyIntersections.G.IsogenyCoefficientsConjugate) : ModularUnlikelyIntersections.G.CyclicSubgroupGaloisStable := by
  intro F l hl L hRoots12 hLHyp w N hN hNHyp L' hL' hAfterL σ hF
  have hs : σ l = l := hF l hl
  have hEvalEq18 : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff (σ l)) = CyclicIsogenyBounds.f (σ l) := by rw [hs]; exact hRoots12
  obtain ⟨-, hMid, -⟩ := CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective l L hRoots12
  obtain ⟨-, hDelta11, hEvalSpec4⟩ := CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective (σ l) L hEvalEq18
  set P := ModularUnlikelyIntersections.G.uniformizedPoint L l w with hPEq
  obtain ⟨w'', hw''⟩ : ∃ w'', ModularUnlikelyIntersections.G.uniformizedPoint L (σ l) w'' = ModularUnlikelyIntersections.G.mapAffinePoints σ l P := hEvalSpec4 _
  have hNSmulZero : (N : ℤ) • P = 0 := by
    rw [hPEq, ← latticePoint_zsmul2 l L hRoots12]
    exact (hMid _).2 (by exact_mod_cast hNHyp)
  have hMulMem2 : (N : ℂ) * w'' ∈ L.lattice := by
    have e := latticePoint_zsmul2 (σ l) L hEvalEq18 N w''
    rw [hw'', ← map_zsmul, hNSmulZero, map_zero] at e
    exact_mod_cast (hDelta11 _).1 e
  obtain ⟨L'', hSpanSpec⟩ := CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent.exists_lattice_adjoin_torsion L w'' N hN hMulMem2
  obtain ⟨hg2, hg3⟩ := hGSpec4 σ l L L hRoots12 hEvalEq18 w N hN hNHyp L' hL' w'' hw'' L'' hSpanSpec
  have hj : ModularUnlikelyIntersections.P.periodJInvariant L'' = ModularUnlikelyIntersections.P.periodJInvariant L' := by
    have : ModularUnlikelyIntersections.P.periodJInvariant L'' = σ (ModularUnlikelyIntersections.P.periodJInvariant L') := by
      unfold ModularUnlikelyIntersections.P.periodJInvariant; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ hAfterL]
  obtain ⟨s, hs0, hsL⟩ := ModularUnlikelyIntersections.J.latticeJ_properties_holds.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have hLatticeSub : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have hLatticeSubset : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (hSpanSpec z).2 ⟨0, by simpa using hz⟩
  have hScaledLatticeSubset : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (hSpanSpec z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (int_mul_mem_lattice2 L _ hk) (int_mul_mem_lattice2 L _ hMulMem2)
  obtain ⟨n, hn⟩ := hLHyp ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact hScaledLatticeSubset _ ((hmem _).2 ⟨z, hLatticeSub z hz, rfl⟩))
  have hNNe : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnNe : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left hNNe)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl hnNe)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hgNe : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hgNe
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact hnNe hga
  have hbNe : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have haNe : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hbNeC : (b : ℂ) ≠ 0 := by exact_mod_cast hbNe
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have hCancel := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff hbNeC]
    linear_combination hCancel
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine natAbs_eq_one_of_div_sublattice L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', hzEq3⟩ := (hmem z).1 (hLatticeSubset z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← hzEq3, hsab]; ring
    have h1 : (a : ℂ) * z' / b / a = z' / b := by field_simp
    have e : z / a = (u : ℂ) * z + (v : ℂ) * z' := by
      calc z / a = z' / b := by rw [hz2, h1]
        _ = z' / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (u : ℂ) * ((a : ℂ) * z' / b) + (v : ℂ) * z' := by
          rw [mul_add]; congr 1
          · ring
          · field_simp
        _ = (u : ℂ) * z + (v : ℂ) * z' := by rw [← hz2]
    rw [e]
    exact L'.lattice.add_mem (int_mul_mem_lattice2 L' u (hLatticeSub z hz)) (int_mul_mem_lattice2 L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine natAbs_eq_one_of_div_sublattice L L'' w'' hSpanSpec b hbNe fun z hz => ?_
    have hMulMem : s * z ∈ L''.lattice := (hmem _).2 ⟨z, hLatticeSub z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (int_mul_mem_lattice2 L'' v (hLatticeSubset z hz)) (int_mul_mem_lattice2 L'' u hMulMem)
  have hWMemDoublePrime : w'' ∈ L''.lattice := (hSpanSpec w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', hzEq3⟩ := (hmem _).1 hWMemDoublePrime
  have hWMemPrime : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← hzEq3, h, one_mul]; exact hz'
    · rw [← hzEq3, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 hWMemPrime
  have hfix : ModularUnlikelyIntersections.G.pointConjFixed σ l hs P = ModularUnlikelyIntersections.G.uniformizedPoint L l w'' := by
    show cast _ (ModularUnlikelyIntersections.G.mapAffinePoints σ l P) = _
    rw [← hw'']
    exact cast_latticePoint_eq L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨logHeight_add_le_add, -, -⟩ := CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective l L hRoots12
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 L (CyclicIsogenyBounds.legendreA2Coeff l) (CyclicIsogenyBounds.legendreCurveAt l) ((k : ℂ) * w + (w'' - k * w))
  rw [logHeight_add_le_add, (hMid _).2 hk, add_zero]
  exact (latticePoint_zsmul2 l L hRoots12 k w).symm

end

end ModularUnlikelyIntersections.G.Iterate3

namespace ModularUnlikelyIntersections.G

theorem galois_orbit_cyclic_holds (h : hOneLe11) : CyclicSubgroupGaloisStable := Iterate3.galois_invariance_of_period_relation h.1

end ModularUnlikelyIntersections.G
