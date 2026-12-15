/- Reading edition
Proves a lower bound 5p⁴/‖ω1‖⁴ for the second derivative sum over an affine torsion line,
isolating the dominant term and bounding other contributions through height conditions on
the direction.
-/

module
public import P.Consequences.I.IndependentSumStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

open StatementData Real Module Matrix Complex
open scoped Classical

namespace LineSumLowerBound

noncomputable def latticeVector (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := (v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂

def torsionNumerator {p : ℕ} (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => ((a i).val : ℤ) - p * m i

theorem line_invariant_smul_of_ne_zero {p : ℕ} [Fact p.Prime] (ν : Fin 2 → ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    rowLineStabilizer (t • ν) = rowLineStabilizer ν := by
  ext a
  simp only [rowLineStabilizer, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h2 : t • (ν ᵥ* a) = t • (s • ν) := by rw [hs, smul_comm]
    exact smul_right_injective _ ht h2
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem single_cast_eq_basisVec {p : ℕ} :
    (fun i => ((Pi.single 0 1 : Fin 2 → ℤ) i : ZMod p)) = basisVecFirst p := by
  funext i; fin_cases i <;> simp [basisVecFirst]

theorem norm_ge_hundred_of_line_member {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p} (hp : 10 ^ 8 ≤ p)
    (hLargeLift : ∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 →
      rowLineStabilizer ν = rowLineStabilizer (fun i => (μ i : ZMod p)) → p < max (μ 0).natAbs (μ 1).natAbs ^ 4)
    {v : Fin 2 → ℤ} (hWitness : (fun i => (v i : ZMod p)) ∈ affineLine (basisVecFirst p) ν)
    (hNonzero : v ≠ Pi.single 0 1) : (100 : ℝ) ≤ ‖v‖ := by
  set μ : Fin 2 → ℤ := v - Pi.single 0 1 with hμ
  have hμ0 : μ ≠ 0 := sub_ne_zero.mpr hNonzero
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hWitness).2
  have hcast : (fun i => (μ i : ZMod p)) = t • ν := by
    have h1 := congrFun ht
    funext i
    have h2 := congrFun (single_cast_eq_basisVec (p := p)) i
    simp only [hμ, Pi.sub_apply, Int.cast_sub, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
    rw [h1 i, h2]; ring
  have hM : 101 ≤ max (μ 0).natAbs (μ 1).natAbs := by
    by_cases h0 : (fun i => (μ i : ZMod p)) = 0
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hμ0 (funext h)
      have hdvd : (p : ℤ) ∣ μ i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i)
      have hle : p ≤ (μ i).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)
      fin_cases i <;> simp at hle <;> omega
    · have htne : t ≠ 0 := by rintro rfl; exact h0 (by rw [hcast, zero_smul])
      have hb : rowLineStabilizer ν = rowLineStabilizer (fun i => (μ i : ZMod p)) := by rw [hcast, line_invariant_smul_of_ne_zero ν htne]
      have hlt := hLargeLift μ h0 hb
      by_contra hle
      push Not at hle
      have : max (μ 0).natAbs (μ 1).natAbs ^ 4 ≤ 100 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
  have key : ∀ i, 101 ≤ (μ i).natAbs → (100 : ℝ) ≤ ‖v‖ := by
    intro i hi
    have hVEq : v i = μ i + (Pi.single 0 1 : Fin 2 → ℤ) i := by simp [hμ]
    have hs : |(Pi.single 0 1 : Fin 2 → ℤ) i| ≤ 1 := by fin_cases i <;> simp
    have hai : (101 : ℤ) ≤ |μ i| := by rw [← Int.natCast_natAbs]; exact_mod_cast hi
    have hAbsGe : (100 : ℤ) ≤ |v i| := by
      rw [hVEq]
      have := abs_sub_abs_le_abs_sub (μ i) (-(Pi.single 0 1 : Fin 2 → ℤ) i)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    calc (100 : ℝ) ≤ |((v i : ℤ) : ℝ)| := by exact_mod_cast hAbsGe
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  rcases le_max_iff.mp hM with h | h
  · exact key 0 h
  · exact key 1 h

theorem torsionNumerator_cast_eq {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    (fun i => (torsionNumerator a m i : ZMod p)) = a := by
  funext i; simp [torsionNumerator]

theorem torsionNumerator_injective {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (torsionNumerator a) := by
  intro m m' h
  funext i
  have h1 := congrFun h i
  simp only [torsionNumerator, sub_right_inj] at h1
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne p) h1

theorem torsion_lift_sub_lattice_vector_eq_div {p : ℕ} [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    torsionLift Λ a - latticeVector Λ m = latticeVector Λ (torsionNumerator a m) / p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [torsionLift, latticeVector, torsionNumerator]
  push_cast
  field_simp
  ring

theorem latticePoint_eq_zero (Λ : PeriodPair) {v : Fin 2 → ℤ} (h : latticeVector Λ v = 0) : v = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (v 0) (v 1) (by
    simp only [Complex.real_smul]; push_cast; exact h)
  funext i; fin_cases i
  · exact_mod_cast this.1
  · exact_mod_cast this.2

theorem latticePoint_inv_pow_summable (Λ : PeriodPair) : Summable fun v : Fin 2 → ℤ => ‖latticeVector Λ v‖⁻¹ ^ 4 := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = latticeVector Λ v := fun v => by
    simp [e, latticeVector, PeriodPair.latticeEquiv_symm_apply]
  have hs := ZLattice.summable_norm_pow_inv Λ.lattice 4 (by simp)
  have := (e.summable_iff (f := fun z : Λ.lattice => ‖(z : ℂ)‖⁻¹ ^ 4)).mpr hs
  simpa [Function.comp_def, he] using this

theorem hasSum_second_deriv_over_coords (hSummable19 : WeierstrassPFourthPowerSum) (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasSum (fun m : Fin 2 → ℤ => 6 / (z - latticeVector Λ m) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = latticeVector Λ v := fun v => by
    simp [e, latticeVector, PeriodPair.latticeEquiv_symm_apply]
  have := (e.hasSum_iff (f := fun ω : Λ.lattice => 6 / (z - ω) ^ 4)).mpr (hSummable19 Λ z hz)
  simpa [Function.comp_def, he] using this

theorem torsionNumerator_basis_zero {p : ℕ} [Fact p.Prime] :
    torsionNumerator (basisVecFirst p) 0 = Pi.single 0 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  funext i; fin_cases i <;> simp [torsionNumerator, basisVecFirst, ZMod.val_one]

end LineSumLowerBound

open LineSumLowerBound in
theorem line_sum_lower_bound_holds : LineSumLowerBoundStep := by
  intro hSumSpec hSummable19 p _ Λ ν hp hReductionBound _ hLargeLift
  set s := affineLine (basisVecFirst p) ν with hs
  have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hNormGe100 : ∀ a ∈ s, ∀ m, torsionNumerator a m ≠ Pi.single 0 1 → (100 : ℝ) ≤ ‖torsionNumerator a m‖ :=
    fun a ha m hNonzero => norm_ge_hundred_of_line_member hp hLargeLift (by rw [torsionNumerator_cast_eq]; exact ha) hNonzero
  have hat : ∀ a m, torsionNumerator a m = Pi.single 0 1 → a = basisVecFirst p ∧ m = 0 := by
    intro a m h
    have ha : a = basisVecFirst p := by rw [← torsionNumerator_cast_eq a m, h, single_cast_eq_basisVec]
    subst ha
    exact ⟨rfl, torsionNumerator_injective _ (h.trans torsionNumerator_basis_zero.symm)⟩
  have hnot : ∀ a ∈ s, torsionLift Λ a ∉ Λ.lattice := by
    intro a ha hmem
    obtain ⟨m0, n0, h⟩ := PeriodPair.mem_lattice.mp hmem
    have h0 : latticeVector Λ (torsionNumerator a ![m0, n0]) = 0 := by
      have h1 := torsion_lift_sub_lattice_vector_eq_div Λ a ![m0, n0]
      have h2 : latticeVector Λ ![m0, n0] = torsionLift Λ a := by simp [latticeVector, h]
      rw [h2, sub_self, eq_comm, div_eq_zero_iff] at h1
      exact h1.resolve_right (by exact_mod_cast NeZero.ne p)
    have hz := latticePoint_eq_zero Λ h0
    by_cases hw : torsionNumerator a ![m0, n0] = Pi.single 0 1
    · have := congrFun (hz.symm.trans hw) 0
      simp at this
    · have := hNormGe100 a ha _ hw
      rw [hz, norm_zero] at this
      norm_num at this
  set g : (Fin 2 → ℤ) → ℝ := fun v =>
    6 * p ^ 4 * (if (100 : ℝ) ≤ ‖v‖ then ‖latticeVector Λ v‖⁻¹ ^ 4 else 0) with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => by simp only [hg]; split_ifs <;> positivity
  have hgs : Summable g := by
    refine Summable.mul_left _ ((latticePoint_inv_pow_summable Λ).of_nonneg_of_le (fun v => ?_) (fun v => ?_))
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  set c : (Fin 2 → ZMod p) → ℂ := fun a => if a = basisVecFirst p then 6 * p ^ 4 / Λ.ω₁ ^ 4 else 0 with hc
  have hTermIdentity : ∀ (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ), 6 / (torsionLift Λ a - latticeVector Λ m) ^ 4 =
      6 * p ^ 4 / latticeVector Λ (torsionNumerator a m) ^ 4 := by
    intro a m; rw [torsion_lift_sub_lattice_vector_eq_div, div_pow, div_div_eq_mul_div]
  have hNormSubLe : ∀ a ∈ s, ‖(6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ ≤
      ∑' m, g (torsionNumerator a m) := by
    intro a ha
    have hH := (hasSum_second_deriv_over_coords hSummable19 Λ (hnot a ha)).sub (hasSum_ite_eq (0 : Fin 2 → ℤ) (c a))
    refine hH.norm_le_of_bounded (hgs.comp_injective (torsionNumerator_injective a)).hasSum ?_
    intro m
    by_cases hw : torsionNumerator a m = Pi.single 0 1
    · obtain ⟨rfl, rfl⟩ := hat a m hw
      have h1 : latticeVector Λ (torsionNumerator (basisVecFirst p) 0) = Λ.ω₁ := by
        rw [torsionNumerator_basis_zero]; simp [latticeVector]
      simp only [hc, hTermIdentity, h1, ↓reduceIte, sub_self, norm_zero]
      exact hg0 _
    · have hAbsGe := hNormGe100 a ha m hw
      have hIfZero : (if m = 0 then c a else 0) = 0 := by
        split_ifs with hm
        · subst hm
          simp only [hc]
          split_ifs with ha'
          · subst ha'; exact absurd torsionNumerator_basis_zero hw
          · rfl
        · rfl
      rw [hIfZero, sub_zero, hTermIdentity]
      simp only [Function.comp_apply, hg, hAbsGe, ↓reduceIte]
      rw [norm_div, norm_mul, norm_pow, norm_pow, inv_pow, div_eq_mul_inv]
      simp
  have hBasisMem : basisVecFirst p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
  have hSumC : ∑ a ∈ s, c a = 6 * p ^ 4 / Λ.ω₁ ^ 4 := by
    simp only [hc]; rw [Finset.sum_ite_eq' s (basisVecFirst p)]; simp [hBasisMem]
  set ψ : (Fin 2 → ZMod p) → (Fin 2 → ℤ) → ℝ := fun a v =>
    if (fun i => (v i : ZMod p)) = a then g v else 0 with hψ
  have hψs : ∀ a, Summable (ψ a) := fun a =>
    hgs.of_nonneg_of_le (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl])
      (fun v => by simp only [hψ]; split_ifs <;> [exact le_rfl; exact hg0 v])
  have hNormBound : ‖torsionSecondDerivativeSum Λ s - 6 * p ^ 4 / Λ.ω₁ ^ 4‖ ≤ ∑' v, g v := by
    rw [← hSumC, torsionSecondDerivativeSum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ s, ‖(6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, ∑' m, g (torsionNumerator a m) := Finset.sum_le_sum hNormSubLe
      _ ≤ ∑ a ∈ s, ∑' v, ψ a v := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : ∀ m, g (torsionNumerator a m) = ψ a (torsionNumerator a m) := fun m => by
          simp only [hψ, torsionNumerator_cast_eq, ↓reduceIte]
        simp only [h1]
        exact tsum_comp_le_tsum_of_inj (hψs a)
          (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl]) (torsionNumerator_injective a)
      _ = ∑' v, ∑ a ∈ s, ψ a v := (Summable.tsum_finsetSum fun a _ => hψs a).symm
      _ ≤ ∑' v, g v := by
        refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun a _ => hψs a) hgs
        simp only [hψ]
        rw [Finset.sum_ite_eq]
        split_ifs <;> [exact le_rfl; exact hg0 v]
  have hTailBound := (hSumSpec Λ hReductionBound).2 100 (by norm_num)
  have hTsumEq : ∑' v, g v = 6 * p ^ 4 *
      ∑' v : Fin 2 → ℤ, (if (100 : ℝ) ≤ ‖v‖ then ‖(v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
    simp only [hg, latticeVector]; exact tsum_mul_left
  have hF : ‖6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4‖ = 6 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by simp
  have hNormSubNorm := norm_sub_norm_le (6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4) (torsionSecondDerivativeSum Λ s)
  rw [norm_sub_rev, hF] at hNormSubNorm
  have hA : 0 < ‖Λ.ω₁‖ ^ 4 := by positivity
  have hX : 0 ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have hB : 6 * (p : ℝ) ^ 4 * (30 / (100 ^ 2 * ‖Λ.ω₁‖ ^ 4)) = 18 / 1000 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by
    field_simp; ring
  have hC : 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 6 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have hD : 5 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have hCoeffNonneg : (0 : ℝ) ≤ 6 * p ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hTailBound hCoeffNonneg
  rw [hD]
  rw [hC] at hNormSubNorm
  rw [hB] at hmul
  linarith [hNormBound, hTsumEq]

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
