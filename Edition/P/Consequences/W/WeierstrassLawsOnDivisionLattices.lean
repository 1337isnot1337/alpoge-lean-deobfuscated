/- Reading edition
Derives the doubling formulas for the Weierstrass function and its derivative and verifies
the abstract coordinate laws for subfield-valued division points.
-/

module
public import P.Consequences.W.WeierstrassCoordinateLawsAndDivisionLattices
import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
import P.Consequences.W.WeierstrassAdditionDerivativeForm
import P.Consequences.W.WeierstrassPAdditionByConstancy
import P.Consequences.W.WeierstrassHalfPeriodsAndDiscriminant
import P.Consequences.W.WeierstrassPrincipalPartLimits
import P.Consequences.W.WeierstrassPSecondDerivative

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal
open Filter Topology

private theorem wp_and_deriv_double (M : PeriodPair) {z : ℂ} (hz : z ∉ M.lattice)
    (h2 : z + z ∉ M.lattice) :
    M.weierstrassP (z + z) =
        ((12 * M.weierstrassP z ^ 2 - M.g₂) / (2 * M.derivWeierstrassP z)) ^ 2 / 4 -
          2 * M.weierstrassP z ∧
      M.derivWeierstrassP (z + z) = -(M.derivWeierstrassP z + (12 * M.weierstrassP z ^ 2 - M.g₂) /
        (2 * M.derivWeierstrassP z) * (M.weierstrassP (z + z) - M.weierstrassP z)) := by
  obtain ⟨hP, hP'⟩ := weierstrassP_derivative_identities M z hz
  obtain ⟨hQ, hQ'⟩ := weierstrassP_derivative_identities M (z + z) h2
  have hY : M.derivWeierstrassP z ≠ 0 := fun h ↦
    h2 (two_mul z ▸ ((discriminant_and_zeros_of_wp_fibers weierstrassP_surjective_and_fibers M).2 z hz).1 h)
  have hs := hasDerivAt_iff_tendsto_slope.1 hP
  have hs' := hasDerivAt_iff_tendsto_slope.1 hP'
  have hw : ∀ᶠ w in 𝓝[≠] z, w ∉ M.lattice :=
    nhdsWithin_le_nhds (M.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hNonzero : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
  have hsAux7 : ∀ᶠ w in 𝓝[≠] z, slope M.weierstrassP z w ≠ 0 := hs.eventually_ne hY
  have hGood : ∀ᶠ w in 𝓝[≠] z, w ∉ M.lattice ∧ w ≠ z ∧ M.weierstrassP z ≠ M.weierstrassP w := by
    filter_upwards [hw, hNonzero, hsAux7] with w h₁ h₂ h₃
    refine ⟨h₁, h₂, fun h ↦ h₃ ?_⟩
    rw [slope_def_field, h, sub_self, zero_div]
  have hl : Tendsto (fun w ↦ weierstrassSecantSlope M z w) (𝓝[≠] z)
      (𝓝 ((6 * M.weierstrassP z ^ 2 - M.g₂ / 2) / M.derivWeierstrassP z)) := by
    refine (hs'.div hs hY).congr' ?_
    filter_upwards [hNonzero] with w hwz
    simp only [Pi.div_apply, slope_def_field, weierstrassSecantSlope]
    rw [div_div_div_cancel_right₀ (sub_ne_zero.2 hwz), ← neg_div_neg_eq, neg_sub, neg_sub]
  have hAdd2 : Tendsto (fun w ↦ z + w) (𝓝[≠] z) (𝓝 (z + z)) :=
    ((continuous_const.add continuous_id).tendsto' z (z + z) rfl).mono_left nhdsWithin_le_nhds
  have hPz : Tendsto M.weierstrassP (𝓝[≠] z) (𝓝 (M.weierstrassP z)) :=
    hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hGeneratedAux : Tendsto (fun w ↦ M.weierstrassP (z + w)) (𝓝[≠] z) (𝓝 (M.weierstrassP (z + z))) :=
    hQ.continuousAt.tendsto.comp hAdd2
  have hPowNonnegQ : Tendsto (fun w ↦ M.derivWeierstrassP (z + w)) (𝓝[≠] z)
      (𝓝 (M.derivWeierstrassP (z + z))) :=
    hQ'.continuousAt.tendsto.comp hAdd2
  have hl' : (12 * M.weierstrassP z ^ 2 - M.g₂) / (2 * M.derivWeierstrassP z) =
      (6 * M.weierstrassP z ^ 2 - M.g₂ / 2) / M.derivWeierstrassP z := by
    field_simp
    ring
  rw [hl']
  have hx : M.weierstrassP (z + z) = ((6 * M.weierstrassP z ^ 2 - M.g₂ / 2) /
      M.derivWeierstrassP z) ^ 2 / 4 - 2 * M.weierstrassP z := by
    have hlim := (((hl.pow 2).div_const 4).sub (tendsto_const_nhds (x := M.weierstrassP z))).sub hPz
    refine (tendsto_nhds_unique (hGeneratedAux.congr' ?_) hlim).trans (by ring)
    filter_upwards [hGood] with w hg
    exact weierstrassP_add_of_fiber_deriv_pole weierstrassP_surjective_and_fibers weierstrassP_derivative_identities
      weierstrass_pole_limits M z w hz hg.1 hg.2.2
  refine ⟨hx, ?_⟩
  have hlim := ((tendsto_const_nhds (x := M.derivWeierstrassP z)).add
    (hl.mul (hGeneratedAux.sub (tendsto_const_nhds (x := M.weierstrassP z))))).neg
  refine tendsto_nhds_unique (hPowNonnegQ.congr' ?_) hlim
  filter_upwards [hGood] with w hg
  exact addition_to_derivative_addition weierstrassP_derivative_identities
    (weierstrassP_add_of_fiber_deriv_pole weierstrassP_surjective_and_fibers weierstrassP_derivative_identities
      weierstrass_pole_limits) M z w hz hg.1 hg.2.2

theorem division_points_coordinate_laws (M : PeriodPair) (K : Subfield ℂ) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) :
    WeierstrassCoordinateLaws (periodSubgroup M m) (⟨M.g₂, hg₂⟩ : K) ⟨M.g₃, hg₃⟩ (divisionPointX M K m) (divisionPointY M K m) := by
  have hN : ∀ a : divisionLattice M m, a ∈ periodSubgroup M m ↔ (a : ℂ) ∈ M.lattice := fun _ ↦ Iff.rfl
  have hX : ∀ a : divisionLattice M m, a ∉ periodSubgroup M m →
      (divisionPointX M K m a : ℂ) = M.weierstrassP a := fun a ha ↦ by
    simp [divisionPointX, (hK a a.2 ((hN a).not.1 ha)).1]
  have hY : ∀ a : divisionLattice M m, a ∉ periodSubgroup M m →
      (divisionPointY M K m a : ℂ) = M.derivWeierstrassP a := fun a ha ↦ by
    simp [divisionPointY, (hK a a.2 ((hN a).not.1 ha)).2]
  have hXe : ∀ a b : divisionLattice M m, a ∉ periodSubgroup M m → b ∉ periodSubgroup M m →
      (divisionPointX M K m a = divisionPointX M K m b ↔ M.weierstrassP a = M.weierstrassP b) :=
    fun a b ha hb ↦ by rw [← hX a ha, ← hX b hb, Subtype.ext_iff]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a b hab ↦ ?_, fun a b ha hb hab hNonzero ↦ ?_,
    fun a ha h2 ↦ ?_, fun a b ha hb he ↦ ?_, fun a ha ↦ ?_⟩
  · apply Subtype.ext
    push_cast [hX a ha, hY a ha]
    exact M.derivWeierstrassP_sq a ((hN a).not.1 ha)
  · have hna : -a ∉ periodSubgroup M m := neg_mem_iff.not.2 ha
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hX _ hna, hX a ha, AddSubgroup.coe_neg, M.weierstrassP_neg]
    · rw [Subfield.coe_neg, hY _ hna, hY a ha, AddSubgroup.coe_neg, M.derivWeierstrassP_neg]
  · have hc : (a : ℂ) = b + ((a - b : divisionLattice M m) : ℂ) := by push_cast; ring
    have hP : M.weierstrassP a = M.weierstrassP b := by
      rw [hc, M.weierstrassP_add_coe b ⟨_, (hN _).1 hab⟩]
    have hQ : M.derivWeierstrassP a = M.derivWeierstrassP b := by
      rw [hc, M.derivWeierstrassP_add_coe b ⟨_, (hN _).1 hab⟩]
    exact ⟨by simp only [divisionPointX, hP], by simp only [divisionPointY, hQ]⟩
  · have hne' : M.weierstrassP a ≠ M.weierstrassP b := (hXe a b ha hb).not.1 hNonzero
    have hP := weierstrassP_add_of_fiber_deriv_pole weierstrassP_surjective_and_fibers weierstrassP_derivative_identities
      weierstrass_pole_limits M a b ((hN a).not.1 ha) ((hN b).not.1 hb) hne'
    have hQ := addition_to_derivative_addition weierstrassP_derivative_identities
      (weierstrassP_add_of_fiber_deriv_pole weierstrassP_surjective_and_fibers weierstrassP_derivative_identities
        weierstrass_pole_limits) M a b ((hN a).not.1 ha) ((hN b).not.1 hb) hne'
    rw [weierstrassSecantSlope] at hP hQ
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · push_cast [hX a ha, hX b hb, hX _ hab, hY a ha, hY b hb]
      exact hP
    · push_cast [hX a ha, hX b hb, hX _ hab, hY a ha, hY b hb, hY _ hab]
      exact hQ
  · obtain ⟨hP, hQ⟩ := wp_and_deriv_double M ((hN a).not.1 ha) ((hN _).not.1 h2)
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · push_cast [hX a ha, hX _ h2, hY a ha]
      exact hP
    · push_cast [hX a ha, hX _ h2, hY a ha, hY _ h2]
      exact hQ
  · rw [hN, hN]
    push_cast
    exact (weierstrassP_surjective_and_fibers M).2 a ((hN a).not.1 ha) b ((hN b).not.1 hb)
      ((hXe a b ha hb).1 he)
  · rw [hN, AddSubgroup.coe_add, ← two_mul,
      ← (discriminant_and_zeros_of_wp_fibers weierstrassP_surjective_and_fibers M).2 a ((hN a).not.1 ha), ← hY a ha]
    exact ZeroMemClass.coe_eq_zero.symm

end ArithmeticResults.DegreeTheory
