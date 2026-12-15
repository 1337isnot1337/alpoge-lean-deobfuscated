/- Reading edition
Computes the Legendre j-invariant, shows lattice j-invariants transform under field
automorphisms, and derives Galois equivariance of modular relations from conjugation of
isogenous lattice coefficients.
-/

import Mathlib
import P.AdditionalResults.I.IsogenyCoefficientConjugation
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.L.LatticeJInvariantProperties
import P.AdditionalResults.C.CyclicTorsionOverlattice
import P.AdditionalResults.M.ModularConstructionOfLegendrePeriods
import P.AdditionalResults.P.PeriodMatrixPrimitivityAndIntegrality
import P.AdditionalResults.L.LatticeQuotientIsogenyFormulas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.ZeroEstimate

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem legendre_jInvariant_formula (l : ℂ) : (CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (CyclicIsogenyBounds.legendreCurveAt l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff]
    ring
  have hD : (CyclicIsogenyBounds.legendreCurveAt l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem exists_legendre_variable_change (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ = x := by
  have hDegreeSix : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [hDegreeSix]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have hNe19 : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have hNeZero33 : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, hNe19, hNeZero33, ?_⟩
  rw [legendre_jInvariant_formula, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ hNe19)
    (pow_ne_zero _ (sub_ne_zero.mpr hNeZero33))), mul_one]

theorem legendre_jInvariant_conj (σ : ℂ →+* ℂ) (l : ℂ) :
    (CyclicIsogenyBounds.legendreCurveAt (σ l)).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt (σ l)).Δ = σ ((CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ) := by
  rw [legendre_jInvariant_formula, legendre_jInvariant_formula]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem jOfLattice_conj (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : ModularUnlikelyIntersections.P.periodJInvariant L'' = σ (ModularUnlikelyIntersections.P.periodJInvariant L') := by
  unfold ModularUnlikelyIntersections.P.periodJInvariant
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem jOfLattice_eq_of_lattice_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : ModularUnlikelyIntersections.P.periodJInvariant L = ModularUnlikelyIntersections.P.periodJInvariant L' := by
  obtain ⟨a, b⟩ := ModularUnlikelyIntersections.J.WeierstrassLattices.invariants_eq_of_lattice_eq L L' h
  unfold ModularUnlikelyIntersections.P.periodJInvariant
  rw [a, b]

theorem jOfLattice_periodPair (a b : ℂ) (h : 0 < (b / a).im) :
    ModularUnlikelyIntersections.P.periodJInvariant (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio a b h) = jComplex (b / a) :=
  ModularUnlikelyIntersections.J.latticeJ_properties_holds.1 _ h

theorem uniformization_nat_mul (l : ℂ) (L : PeriodPair) (hc : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • uniformizedPoint L l z = 0 := by
  obtain ⟨hFirstBound, hSecondBound, -⟩ := CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective l L hc
  have e : uniformizedPoint L l ((k : ℂ) * z) = k • uniformizedPoint L l z := by
    have := map_nsmul (CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformizationAddHom l L hFirstBound) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (hSecondBound _).symm

theorem diff_ne_zero (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem modular_related_of_min_order (l : ℂ) (BoxOutputIndex L'' : PeriodPair) (hc : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast BoxOutputIndex (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l)
    (hPeriod8 : CyclicIsogenyBounds.PeriodMethod.IsReduced3 BoxOutputIndex) (w : ℂ) (hA : IsCyclicExtension BoxOutputIndex L'' w) (N : ℕ) (hN : 0 < N)
    (hMulMem17 : (N : ℂ) * w ∈ BoxOutputIndex.lattice) (hMinimal12 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ BoxOutputIndex.lattice → N ≤ k) :
    IsModularRelated N (ModularUnlikelyIntersections.P.periodJInvariant BoxOutputIndex) (ModularUnlikelyIntersections.P.periodJInvariant L'') := by
  obtain ⟨P, hP, hPSpec⟩ := CyclicIsogenyBounds.PeriodMethod.exists_reduced_period_pair L''
  have hsub : BoxOutputIndex.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : BoxOutputIndex.ω₁ ∈ BoxOutputIndex.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : BoxOutputIndex.ω₂ ∈ BoxOutputIndex.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with hMDef
  have h0 : BoxOutputIndex.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : BoxOutputIndex.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have hPeriodStep := CyclicIsogenyBounds.PeriodMethod.subgroup_size_determinant_formula l BoxOutputIndex P M hc h0 h1
  have hValueEq : CyclicIsogenyBounds.PeriodMethod.U.latticeImageSubgroup BoxOutputIndex P (CyclicIsogenyBounds.legendreA2Coeff l) (CyclicIsogenyBounds.legendreCurveAt l) = CyclicIsogenyBounds.PeriodMethod.U.latticeImageSubgroup BoxOutputIndex L'' (CyclicIsogenyBounds.legendreA2Coeff l) (CyclicIsogenyBounds.legendreCurveAt l) := by
    simp only [CyclicIsogenyBounds.PeriodMethod.U.latticeImageSubgroup, hP]
  rw [hValueEq, kernel_eq_zmultiples l BoxOutputIndex L'' hc w hA, CyclicIsogenyBounds.legendreSubgroupCard, Nat.card_zmultiples] at hPeriodStep
  have hao : addOrderOf (uniformizedPoint BoxOutputIndex l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(uniformization_nat_mul l BoxOutputIndex hc w N).1 hMulMem17, fun m hm hm0 h => ?_⟩
    exact absurd (hMinimal12 m hm0 ((uniformization_nat_mul l BoxOutputIndex hc w m).2 h)) (not_le.2 hm)
  rw [hao] at hPeriodStep
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := CyclicIsogenyBounds.PeriodMethod.period_matrix_primitivity BoxOutputIndex P M h0 h1 ⟨w, hwP, fun k hk hMinDeg => hPeriodStep ▸ hMinimal12 k hk hMinDeg⟩
  have hP1 := diff_ne_zero P hPSpec.1
  have hBoundedFact := diff_ne_zero BoxOutputIndex hPeriod8.1
  set z := BoxOutputIndex.ω₂ / BoxOutputIndex.ω₁ with hzDef
  set z' := P.ω₂ / P.ω₁ with hzPrimeDef
  have hz : z * BoxOutputIndex.ω₁ = BoxOutputIndex.ω₂ := div_mul_cancel₀ _ hBoundedFact
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have hKeyRe := congrArg Complex.re key
  have hKeyImEq := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hKeyRe hKeyImEq
  have hDetFormula : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * hKeyImEq + ((n0 : ℝ) * z'.im) * hKeyRe
  have hpos : 0 < M.det := by
    have hDetNeZero : M.det ≠ 0 := by
      intro h
      rw [h] at hPeriodStep
      simp at hPeriodStep
      omega
    have hZPrimeImPos : 0 < z'.im := hPSpec.1
    have hb : 0 < z.im := hPeriod8.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt hZPrimeImPos
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [hDetFormula] at hDetNeZero ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with hgDef
  have hDetEq : g.det = M.det := by
    rw [hDetFormula]
    simp [g, Matrix.det_fin_two_of]
    ring
  have hRelated : IsPosDetMobiusImage g z' z := by
    refine ⟨hDetEq ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := ModularUnlikelyIntersections.J.isogeny_of_mobius_spec g z' z hPSpec.1 hRelated
  have hcont : ModularUnlikelyIntersections.J.continuous_level_four_map g = 1 := by
    apply hprim
    have dA : ((ModularUnlikelyIntersections.J.continuous_level_four_map g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have hDvdRowGcd : ((ModularUnlikelyIntersections.J.continuous_level_four_map g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have hDvdTopLeft := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have hDvdTopRight := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have hDvdBottomLeft := hDvdRowGcd.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have hDvdBottomRight := hDvdRowGcd.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact hDvdBottomRight
    · exact hDvdBottomLeft
    · exact hDvdTopRight
    · exact hDvdTopLeft
  have hN' : (g.det / ((ModularUnlikelyIntersections.J.continuous_level_four_map g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, hDetEq]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [ModularUnlikelyIntersections.J.latticeJ_properties_holds.1 BoxOutputIndex hPeriod8.1, ← jOfLattice_eq_of_lattice_eq P L'' hP, ModularUnlikelyIntersections.J.latticeJ_properties_holds.1 P hPSpec.1]
  exact ModularUnlikelyIntersections.J.isogeny_symm_spec _ _ _ hR

theorem hecke_equivariant_of_conj (hTR : ModularUnlikelyIntersections.G.IsogenyCoefficientsConjugate) : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNNeZero : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hNe19, hNeZero33, hlj⟩ := exists_legendre_variable_change (jScaled τ)
  obtain ⟨L, -, hc⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_period_realization l hNe19 hNeZero33
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : ModularUnlikelyIntersections.P.periodJInvariant (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ) = jScaled τ := by
    rw [jOfLattice_periodPair, div_one, ModularUnlikelyIntersections.jComplex_coe]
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
  have hMulMem17 : (N : ℂ) * (s / N) ∈ L.lattice := (hMemLatticeIff _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hMinimal12 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk hMinDeg
    obtain ⟨m, n, e⟩ := (hMemLatticeIff _).1 hMinDeg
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
  obtain ⟨L', hL'⟩ := CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent.exists_lattice_adjoin_torsion L (s / N) N hN hMulMem17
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
  have hLPrimeImage : ModularUnlikelyIntersections.P.periodJInvariant L' = jScaled τ' := by
    rw [← jOfLattice_eq_of_lattice_eq _ _ hLatticeEqLPrime, jOfLattice_periodPair, hq, ModularUnlikelyIntersections.jComplex_coe]
  have hSigmaNeZero : σ l ≠ 0 := (map_ne_zero σ).mpr hNe19
  have hσ1 : σ l ≠ 1 := fun h => hNeZero33 (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨BoxOutputIndex, hCoeffSpec4, hcs⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_period_realization (σ l) hSigmaNeZero hσ1
  obtain ⟨-, -, hsurj⟩ := CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective (σ l) BoxOutputIndex hcs
  obtain ⟨w'', hw''⟩ := hsurj (mapAffinePoints σ l (uniformizedPoint L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ BoxOutputIndex.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [uniformization_nat_mul (σ l) BoxOutputIndex hcs, uniformization_nat_mul l L hc]
    change k • CyclicIsogenyBounds.PeriodMethod.U.uniformizationPoint2 BoxOutputIndex (CyclicIsogenyBounds.legendreA2Coeff (σ l)) (CyclicIsogenyBounds.legendreCurveAt (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (pointConj_injective σ l)]
  obtain ⟨L'', hLSpec⟩ := CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent.exists_lattice_adjoin_torsion BoxOutputIndex w'' N hN ((key N).2 hMulMem17)
  obtain ⟨h2, h3⟩ := hTR σ l L BoxOutputIndex hc hcs (s / N) N hN hMulMem17 L' hL' w'' hw'' L'' hLSpec
  have hR := modular_related_of_min_order (σ l) BoxOutputIndex L'' hcs hCoeffSpec4 w'' hLSpec N hN ((key N).2 hMulMem17)
    (fun k hk hMinDeg => hMinimal12 k hk ((key k).1 hMinDeg))
  rwa [jOfLattice_conj σ L' L'' h2 h3, hLPrimeImage, ModularUnlikelyIntersections.J.latticeJ_properties_holds.2.1 BoxOutputIndex (σ l) hcs, legendre_jInvariant_conj, hlj] at hR

end

end ModularUnlikelyIntersections.G.ZeroEstimate

namespace ModularUnlikelyIntersections.G

theorem hecke_relation_galois_equivariant : HeckeRelationGaloisEquivariant := ZeroEstimate.hecke_equivariant_of_conj isogeny_coefficients_conjugate_holds

end ModularUnlikelyIntersections.G
