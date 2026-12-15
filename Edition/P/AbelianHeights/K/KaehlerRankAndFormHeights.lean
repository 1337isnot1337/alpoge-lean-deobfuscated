/- Reading edition
Shows the Kähler differentials of a field have dimension equal to the size of a
transcendence basis, and combines this with fiber and descent inputs for a form height
statement.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open _root_.ArithmeticCore.AbelianHeights2.Neron2 _root_.ArithmeticCore.AbelianHeights2.Dual _root_.ArithmeticCore.AbelianHeights2.Semistable2 NumberField Module

namespace DifferentialRank

theorem finrank_kaehler_eq_card_basis {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (hB : TopFormCoordinates) {T : Fin g → F} (hT : IsFiniteTranscendenceBasis2 L T) : finrank F Ω[F⁄L] = g := by
  obtain ⟨-, hind, hD2⟩ := hB L F g T
  obtain ⟨-, -, D, hD⟩ := hD2 hT
  have hli : LinearIndependent F fun j => KaehlerDifferential.D L F (T j) := by
    by_contra h
    apply hind.1 hT.1
    rw [tripleForm, (exteriorPower.ιMulti F g).map_linearDependent _ h, smul_zero]
  have hSpanTop : ⊤ ≤ Submodule.span F (Set.range fun j => KaehlerDifferential.D L F (T j)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [hD f]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli hSpanTop), Fintype.card_fin]

end DifferentialRank

public theorem form_height_bound_holds :
    CountingPrerequisites → ExistsRegularSpecialization → SmoothMultiplierBound → DimensionZeroModel → HeightBoundTransfer2 → CountingFromDescent := by
  intro k hI hD hL2 hL c hc K _ A S hS m hm H hH
  have hEvalEq : m.formIn2 K A.functionField2 =
      tripleForm K (m.coeff : A.functionField2) fun j => (m.coord j : _) := rfl
  have hx := ((k.dual_points_input K A.functionField2 A.dim).1 m).1
  have hrank : finrank A.functionField2 Ω[A.functionField2⁄K] = A.dim :=
    DifferentialRank.finrank_kaehler_eq_card_basis k.dual_foundation hx
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  suffices h : DegreeBelow2 m (smoothMultipliers2 K (𝓞 K) (m.formIn2 K A.functionField2)) (H +
      ((A.dim * ((c A.dim (finrank ℚ K) + 7) * c A.dim (finrank ℚ K)) : ℕ) : ℝ) *
        (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)) by
    refine ⟨h, fun 𝒩 hN => ?_⟩
    rwa [k.equivariant_lift_exists K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim hrank]
  by_cases h0 : A.dim = 0
  · obtain ⟨ψ, hInjective36, hcov, hB⟩ := hL2 K A m hm h0
    refine hL K A.functionField2 AlgebraicNumbers3 (algebraMap K AlgebraicNumbers3) ψ hInjective36 A.dim m 1 H _ one_ne_zero hcov
      (fun c hc s => by simpa using hB c hc s) hH (by simp [h0])
  obtain ⟨_, L, _, W, ι, _, _, G, δ, n, ⟨𝒞⟩, hcard, hSpec⟩ := hc K A S hS h0
  obtain ⟨F, _, _, ψ, hInjective36, hcov, hSpec2⟩ := hI K A m hm h0
  have hdesc := fun s =>
    hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.functionField2) _ F ψ s hInjective36 hx hSpec2
  have hDiscrNe : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine hL K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hInjective36 A.dim m
    (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _
    (pow_ne_zero _ (mul_ne_zero hDiscrNe (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by simpa [hEvalEq, Function.comp_def] using hdesc s c (hEvalEq ▸ hc)) hH ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 𝒞.ne
  have hd : ((discr L).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hDiscrNe
  have ha := (le_max_left _ _).trans hSpec
  have hb := (le_max_right _ _).trans hSpec
  have hk : ((Fintype.card ι * δ + 6 : ℕ) : ℝ) ≤ c A.dim (finrank ℚ K) + 6 := by
    exact_mod_cast Nat.add_le_add_right hcard 6
  have h1 := mul_le_mul hk ha (Real.log_natCast_nonneg n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul hd (pow_ne_zero _ hn),
    Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  have key := mul_le_mul_of_nonneg_left (add_le_add hb h1) (Nat.cast_nonneg (α := ℝ) A.dim)
  push_cast at key ⊢
  linear_combination key

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
