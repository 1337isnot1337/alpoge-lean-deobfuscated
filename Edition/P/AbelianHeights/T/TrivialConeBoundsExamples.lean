/- Reading edition
Studies the trivial one-variable cone, showing it is bounded by one, satisfies the bound
with zero exponents and thresholds, and fails it for exponent one under any prime
threshold.
-/

module
public import P.AbelianHeights.Z.ZeroLevelWittLifts
public import P.AbelianHeights.T.TrivialConePeriodEncoding

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial SlotRelation.AffineLineExample

theorem trivial_cone_power_frame {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → CoordinateFamily p (trivialCone.θ ⊕ trivialCone.η) k) (g w : ℕ)
    (hx : ∀ j, (x j (.inl ())).coeff 0 ^ w ≠ 0) :
    trivialCone.RegularWittPolynomialFamily x g w fun _ => rename (zeroCoord3 trivialCone) (X (.inl ()) ^ w) where
  homogeneous _ := rename_liftToZero_isWeightedHomogeneous p <| by
    simpa [Cone.lossWeight] using (isWeightedHomogeneous_X k trivialCone.lossWeight (.inl ())).pow w
  weightedDeg_le _ := by
    refine le_trans (Finset.sup_le fun d hd => ?_) (Nat.zero_le g)
    exact (rename_liftToZero_depthWeight_zero _ (mem_support_iff.mp hd)).le
  exists_ne_zero j := ⟨(), (ev_rename_liftToZero (𝒞 := trivialCone) (x j) _).trans_ne (by
    simpa only [map_pow, aeval_X] using hx j)⟩
  cross _ _ _ _ _ _ _ := rfl
  scale _ _ _ y _ _ t ht := by
    refine (ev_rename_liftToZero (𝒞 := trivialCone) _ _).trans
      (Eq.trans ?_ (ev_rename_liftToZero (𝒞 := trivialCone) y _).symm)
    simp only [coeff_zero_pow_mul_of_coeff_zero_eq_one ht]

theorem trivial_cone_bounded_one : trivialCone.HasComplexityAtMost 1 := by
  have hOneCoeff : ∀ a, |(1 : MvPolynomial (trivialCone.θ ⊕ trivialCone.η) ℤ).coeff a| ≤ ((1 : ℕ) : ℤ) := by
    intro a
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨∅, Empty.elim, by simp, by simp, by simp, fun y => y.elim, by simp, by simp, by simp,
    by simp, fun y => y.elim, by simp, fun _ => ⟨by simp, hOneCoeff⟩, fun _ => ⟨by simp, hOneCoeff⟩,
    fun _ i => by simp⟩

theorem trivial_cone_bounds_zero (g : ℕ) : trivialCone.RegularFunctionsWithPrimeBound g 0 0 fun _ => 0 := by
  intro d p _ _ x _
  have h := trivial_cone_power_frame x g 0 (by simp)
  exact ⟨_, fun f => ⟨by simpa using h.homogeneous f, by simp, h.weightedDeg_le f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem trivial_cone_not_bounds_one (g : ℕ) (p₀ : ℕ → ℕ) :
    ¬ trivialCone.RegularFunctionsWithPrimeBound g 0 1 p₀ := by
  intro h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (p₀ 1 + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P, hP, hPSpec, -⟩ := h 1 p hp (fun _ _ => 0)
    fun _ => ⟨fun G hG => by rw [Ideal.mem_bot.1 hG, map_zero], (), by simp⟩
  obtain ⟨f, hf⟩ := hPSpec 0
  refine hf ?_
  have h0 : (P f).coeff 0 = 0 := by
    by_contra hc
    simpa using (hP f).1 hc
  have hz : (fun v : CoordIndex trivialCone.depth =>
      (0 : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff v.1.2) = fun _ => 0 := by
    funext v
    simp
  rw [ev, hz, aeval_zero', constantCoeff_eq, h0, map_zero]

end ArithmeticCore.AbelianHeights2.WittVectors2
