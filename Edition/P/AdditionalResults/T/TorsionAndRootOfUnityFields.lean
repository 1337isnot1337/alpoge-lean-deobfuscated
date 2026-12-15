/- Reading edition
Constructs number fields cutting out a Galois action on finite N-torsion with degree at
most c! times the base degree, and adjoins an N-th root of unity with degree growth at
most N.
-/

import P.AdditionalResults.E.ExtendedProjectImportCollection

namespace FieldOfDefinitionBounds

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber IntermediateField

variable {K M L : ComplexSubfield} [NumberField K] [NumberField M] [NumberField L]

open ArithmeticAuxiliaries in
theorem exists_torsion_field_degree_bound {C : Type} [AddCommGroup C] (w : absoluteGaloisGroup K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset AlgNumbers, ∀ γ : absoluteGaloisGroup K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : ComplexSubfield) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : absoluteGaloisGroup K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  obtain ⟨G, -, h2, h3, h4⟩ := exists_normal_torsion_stabilizer w hf hc
  have h1 : ContainsFiniteStabilizer G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (toRatAlgAut K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixing_subgroup_fixed_field_map h1,
      Subgroup.index_map_of_injective _ (galois_inclusion_injective K), range_galois_inclusion, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (toRatAlgAut K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (toRatAlgAut K γ)).symm.trans ?_
  rw [fixing_subgroup_fixed_field_map h1, Subgroup.mem_map_iff_mem (galois_inclusion_injective K)]

theorem exists_root_of_unity_field {ζ : AlgNumbers} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : ComplexSubfield) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : absoluteGaloisGroup K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : AlgNumbers →+* AlgNumbers).eqLocusField (RingHom.id AlgNumbers)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)}

theorem exists_model_of_compatible_data (z : IsLevelStructure X π W φ l) (le : K ≤ L) (f : ∀ γ : absoluteGaloisGroup L, HasCompatibleGaloisLift ε π φ (AbelianVarietyArithmetic.upper_companion le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : absoluteGaloisGroup L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : Hypotheses.GeometricPoint2 A), ¬ p ∣ N → N • P = 0 → AbelianVarietyArithmetic.upper_companion le γ • P = P) → ∀ N, ¬ p ∣ N → FixesTorsion Y.Φ γ N := by
  classical
  obtain ⟨c, θ, hAction, law⟩ := z.extendedGroupLaw
  let w : absoluteGaloisGroup L →* AddMonoid.End (Hypotheses.GeometricPoint2 A) :=
    (DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 A)).comp (AbelianVarietyArithmetic.upper_companion le)
  let ρ : ι → RatCharSpace n →+ Hypotheses.GeometricPoint2 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, hNNeZero7, hN⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨U, -, u⟩ := law _ (f γ) N hNNeZero7
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ Torsion5.intLattice n := z.low
  have up : ∀ a ∈ Torsion5.intLattice n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := exists_quotient_action_of_family w ρ (Torsion5.intLattice n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, hkd⟩ := ThetaArithmetic.T.CoprimePowerDivisibility.coordinateSubmodule (r := 2) l z.iso.ne
  have fx : ∀ γ : absoluteGaloisGroup L, (∀ (j : ℕ) (P : Hypotheses.GeometricPoint2 A), 2 ^ j • P = 0 → AbelianVarietyArithmetic.upper_companion le γ • P = P) →
      ∀ j, FixesTorsion Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_odd_and_pow_two_smul (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := hkd
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have hBoundProp : ThetaGaloisData ε θ Φ := by
    refine theta_arithmetic_of_inertia_fixed hAction ⟨fun γ N hNNeZero7 => ?_, fun N hNNeZero7 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N hNNeZero7
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : LayeredIndex n N × ι => diagonalEqualizer.FixingAutomorphisms.exists_finite_set_fixing_point (ρ x.2 (hpq2 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := Torsion5.LatticeResidues.exists_residue_mod_lattice hNNeZero7 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AbelianVarietyArithmetic.upper_companion le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.exists_model_with_given_periods.exists_two_power_torsion_fixed.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, hBoundProp, hAction⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : RatCharSpace n ⧸ Torsion5.intLattice n) = x • (p ^ s • a : RatCharSpace n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end FieldOfDefinitionBounds
