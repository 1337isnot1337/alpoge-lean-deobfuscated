/- Reading edition
Derives a surjective additive map from ℂ to the affine Weierstrass group with kernel the
period lattice, assuming the ℘ fiber description and compatible periods.
-/

module
public import P.Consequences.W.WeierstrassPointConstructionAndMapPart2
public import P.Consequences.W.WeierstrassAffineUniformization
public import P.Consequences.W.WeierstrassHalfPeriodsAndDiscriminant
public import P.Consequences.U.UniformizationCoordinateAddition
public import P.Consequences.W.WeierstrassPAdditionByConstancy
public import P.Consequences.W.WeierstrassAdditionDerivativeForm
public import P.Consequences.W.WeierstrassPSecondDerivative
public import P.Consequences.W.WeierstrassPrincipalPartLimits

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private lemma period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private def exceptionalShifts (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma exceptionalShifts_countable (L : PeriodPair) (z : ℂ) :
    (exceptionalShifts L z).Countable :=
  (period_lattice_countable L).union (((period_lattice_countable L).preimage (add_right_injective z)).union
    ((period_lattice_countable L).preimage sub_right_injective))

private lemma coordinate_addition_of_wp_fibers (hF : WeierstrassPFiberDescription) : UniformizationCoordinateAddition :=
  coordinate_addition_of_wp_formulas (weierstrassP_add_of_fiber_deriv_pole hF weierstrassP_derivative_identities weierstrass_pole_limits)
    (addition_to_derivative_addition weierstrassP_derivative_identities
      (weierstrassP_add_of_fiber_deriv_pole hF weierstrassP_derivative_identities weierstrass_pole_limits))

private lemma weierstrass_point_eq_zero_of_mem_lattice {z : ℂ} (hz : z ∈ L.lattice) : weierstrassPoint W L z = 0 := by
  simp [weierstrassPoint, hz]

section Nonsingular

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (uniformizationX W L z) (uniformizationY W L z))
include hW

private lemma weierstrassPoint_eq_some_of_not_mem {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrassPoint W L z = .some _ _ (hW z hz) := by
  simp [weierstrassPoint, hz, hW z hz]

private lemma uniformizationPoint_add_lattice (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    weierstrassPoint W L (z + l) = weierstrassPoint W L z := by
  have hX : uniformizationX W L (z + l) = uniformizationX W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : uniformizationY W L (z + l) = uniformizationY W L z := by
    unfold uniformizationY
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * uniformizationX W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [weierstrass_point_eq_zero_of_mem_lattice hz, weierstrass_point_eq_zero_of_mem_lattice (add_mem hz hl)]
  · have hShiftNotMem : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    rw [weierstrassPoint_eq_some_of_not_mem hW hz, weierstrassPoint_eq_some_of_not_mem hW hShiftNotMem]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma weierstrassPoint_add_nonexceptional (hF : WeierstrassPFiberDescription) (z : ℂ) {t : ℂ}
    (ht : t ∉ exceptionalShifts L z) :
    weierstrassPoint W L (z + t) = weierstrassPoint W L z + weierstrassPoint W L t := by
  simp only [exceptionalShifts, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, uniformizationPoint_add_lattice hW t hz, weierstrass_point_eq_zero_of_mem_lattice hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : uniformizationX W L z ≠ uniformizationX W L t := fun h ↦ hP (by simpa [uniformizationX] using h)
  obtain ⟨hx, hy⟩ := coordinate_addition_of_wp_fibers hF W L z t hz ht hP
  rw [weierstrassPoint_eq_some_of_not_mem hW hs, weierstrassPoint_eq_some_of_not_mem hW hz, weierstrassPoint_eq_some_of_not_mem hW ht,
    Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma weierstrassPoint_add_of_fibers (hF : WeierstrassPFiberDescription) (z w : ℂ) :
    weierstrassPoint W L (z + w) = weierstrassPoint W L z + weierstrassPoint W L w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (exceptionalShifts L (z + w) ∪ exceptionalShifts L w ∪
      (w + ·) ⁻¹' exceptionalShifts L z)ᶜ :=
    ((((exceptionalShifts_countable L _).union (exceptionalShifts_countable L w)).union
      ((exceptionalShifts_countable L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := weierstrassPoint_add_nonexceptional hW hF z ht.2
  rw [← add_assoc, weierstrassPoint_add_nonexceptional hW hF _ ht.1.1,
    weierstrassPoint_add_nonexceptional hW hF w ht.1.2, ← add_assoc] at h
  exact add_right_cancel h

end Nonsingular

private lemma uniformization_nonsingular_of_fibers (hF : WeierstrassPFiberDescription) (hL : IsCompatiblePeriodPair W L) :
    ∀ z ∉ L.lattice, W.toAffine.Nonsingular (uniformizationX W L z) (uniformizationY W L z) :=
  (affine_coordinates_of_fibres_and_zeros hF (discriminant_and_zeros_of_wp_fibers hF) W L hL).1

theorem weierstrassPoint_eq_zero_iff (hF : WeierstrassPFiberDescription) (hL : IsCompatiblePeriodPair W L) (z : ℂ) :
    weierstrassPoint W L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, weierstrass_point_eq_zero_of_mem_lattice⟩
  by_contra hz
  rw [weierstrassPoint_eq_some_of_not_mem (uniformization_nonsingular_of_fibers hF hL) hz] at h
  exact Point.some_ne_zero _ h

theorem weierstrassPoint_exists_some (hF : WeierstrassPFiberDescription) (hL : IsCompatiblePeriodPair W L) {z : ℂ}
    (hz : z ∉ L.lattice) : ∃ h : W.toAffine.Nonsingular (uniformizationX W L z) (uniformizationY W L z),
      weierstrassPoint W L z = .some _ _ h :=
  ⟨_, weierstrassPoint_eq_some_of_not_mem (uniformization_nonsingular_of_fibers hF hL) hz⟩

theorem weierstrass_point_add (hF : WeierstrassPFiberDescription) (hL : IsCompatiblePeriodPair W L) (z w : ℂ) :
    weierstrassPoint W L (z + w) = weierstrassPoint W L z + weierstrassPoint W L w :=
  weierstrassPoint_add_of_fibers (uniformization_nonsingular_of_fibers hF hL) hF z w

theorem weierstrassPoint_surjective (hF : WeierstrassPFiberDescription) (hL : IsCompatiblePeriodPair W L) :
    Function.Surjective (weierstrassPoint W L) := by
  obtain ⟨hW, hsurj⟩ := affine_coordinates_of_fibres_and_zeros hF (discriminant_and_zeros_of_wp_fibers hF) W L hL
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, weierstrass_point_eq_zero_of_mem_lattice L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
    refine ⟨z, ?_⟩
    rw [weierstrassPoint_eq_some_of_not_mem hW hz]
    subst hx hy
    rfl

noncomputable def weierstrassUniformizationHom (hF : WeierstrassPFiberDescription) (hL : IsCompatiblePeriodPair W L) :
    ℂ →+ W.toAffine.Point :=
  AddMonoidHom.mk' (weierstrassPoint W L) (weierstrass_point_add hF hL)

end ArithmeticResults
