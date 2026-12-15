/- Reading edition
P.M14342 · How do bounded theta heights lead to a finite list of period lattices?

The theorem (source lines 12–59) derives EffectivePeriodLatticeFiniteness from
EffectivePeriodLatticeData (P.M11919). Fix b. The hypothesis gives a computable H such that each
lattice Λ of ForBoundedPeriodLattices b n has Ω, symmetric with positive definite imaginary part,
and an invertible complex matrix N, with N⁻¹Λ between k L(Ω) and L(Ω), where k = (H n)! and L(Ω)
is the lattice of all Ω m + m' with m, m' integral. The level-8 theta vector of Ω is proportional to a vector
over a number field. Both the degree of the field and the projective multiplicative height of
that vector are at most H n. The conclusion is a computable function B, and for each n finite
sets S g of at most B n lattices in ℂ^g, such that some invertible complex linear map sends Λ
onto a member of S g, g = dim A.

1. One level for all sizes (lines 16–18). M is 8 times the product of twiceFactorialPeriodBound g
   over all g ≤ b. It depends only on b.
2. Heights at level M (lines 41–52). The theta constants of Ω of level M are given, up to one
   common factor, in a number field L of degree at most Y n. The main theorem of P.M86088, with
   both matrices equal to Ω and the identity as the only map (lines 9–10), passes from level 8 to
   level M. It bounds logHeight by Q (Y n), where Q is the function of that theorem.
3. Finitely many Ω (lines 28 and 50–52). By P.M60084 there is a finite set of matrices Ω' such
   that every L(Ω) is mapped onto one L(Ω') by a complex linear map φ. The count is the one of
   P.M42683: quotients of theta constants are roots of polynomials from a finite list, and equal
   quotients give equivalent lattices.
4. Finitely many lattices for each Ω' (lines 29 and 53–59). The map φ N⁻¹ sends Λ to a subgroup
   between k L(Ω') and L(Ω'). Such a subgroup is determined by its image in L(Ω')/k L(Ω'), which
   has k^(2g) elements. So there are at most 2^(k^(2g)) of them. For g = 1 and k = 2 this bound
   is 16, and the group with 4 elements has 5 subgroups.

B n in line 25 is the product of the bounds in steps 3 and 4, enlarged so that it holds for all
g ≤ b. For g > b the set S g is empty.
-/

import P.Periods.T.ThetaHeightBoundsFromFieldExtensions
import P.Periods.E.EffectiveThetaHeightComparison
import P.Periods.C.CountingPeriodLatticesFromThetaHeights

namespace PeriodLatticeRealization

open Matrix NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

theorem period_comparison_refl {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : HasPolarizedPeriodMaps Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

theorem effective_finiteness_of_period_data (h : EffectivePeriodLatticeData) : EffectivePeriodLatticeFiniteness := fun b => by
  classical
  obtain ⟨H, _, hH, -, h⟩ := h b
  obtain ⟨Q, hQ, q⟩ := exists_computable_log_height_bound
  obtain ⟨M, M₀, hEightDvd, level⟩ : ∃ M ≠ 0, 8 ∣ M ∧ ∀ g ≤ b, twiceFactorialPeriodBound g ∣ M :=
    ⟨8 * ∏ g ∈ Finset.Iic b, twiceFactorialPeriodBound g, by unfold twiceFactorialPeriodBound; positivity, dvd_mul_right _ _,
      fun g l => (Finset.dvd_prod_of_mem _ (Finset.mem_Iic.2 l)).mul_left _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map computable_height_coefficient_lists (AbelianVarietyArithmetic.tailComplementSum.list_length2 .snd)), fun _ => rfl⟩
  have := degree_discriminant_bound_computable
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧
      ∀ n, degreeDiscriminantBound (b + M + (H n).factorial) + H n + (b + b + 1 + M) = Y n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (W (3 ^ (Q (Y n) + Y n)) + 1) ^ (M ^ b * M ^ b * (M ^ b * M ^ b)) * 2 ^ (H n).factorial ^ (b + b),
    by fun_prop, fun n => ?_⟩
  have k₀ := (H n).factorial_ne_zero
  choose S c m using fun g l => exists_finite_period_representatives M₀ hEightDvd (level g l) (3 ^ (Q (Y n) + Y n))
  choose T c' m' using fun g => exists_finite_sublattice_cover (g := g) k₀
  refine ⟨fun g => if l : g ≤ b then (S g l).biUnion (T g) else ∅, fun g => ?_,
    fun K _ A σ U t u hb hA hK good x => ?_⟩
  · beta_reduce
    split_ifs with l
    · have := M₀.bot_lt
      have := k₀.bot_lt
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun Ω _ => c' g Ω).trans (Nat.mul_le_mul ((w _ ▸ c g l).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)))
        (Nat.pow_le_pow_right two_pos ?_)) <;> gcongr <;> assumption
    · exact Nat.zero_le _
  obtain ⟨Ω, N, hOmegaSpec, hN, ker, exp, low, -⟩ := h n K A σ U t u hb hA hK good x
  obtain ⟨P, out, -⟩ := exists_effective_form K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hOmegaSpec hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := exists_bounded_field_of_residues (n := b + M + (H n).factorial) (hb.trans (by omega))
    (by omega) M₀ (by omega) hEightDvd (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.toLevelStructure k₀ r)
    (by omega) k₀ le_add_self fun _ => B.hasCompatibleGaloisLift k₀ r
  rw [← eq] at ker exp low
  replace deg : finrank ℚ L ≤ Y n := y n ▸ le_add_right (le_add_right (le_add_right deg))
  obtain ⟨Ω, mem, φ, hφ⟩ := m _ hA L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_three_pow_of_log_height ((q _ _ 1 M (Y n) L z _ (y n ▸ le_add_left (by omega)) one_ne_zero M₀ deg z.siegelProof
      (low.mono (y n ▸ le_add_right le_add_self)) (period_comparison_refl _)).trans (Nat.cast_le.2 le_self_add)))
  let ψ := φ.symm.trans (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))
  simp only [hA, dite_true]
  refine ⟨u.ker.comap ψ.toLinearMap.toAddMonoidHom, Finset.mem_biUnion.2 ⟨Ω, mem, m' _ _ _ (fun v o => ?_)
    fun v o => ?_⟩, ψ.symm, fun v => iff_of_eq (congrArg (· ∈ u.ker) (ψ.apply_symm_apply v))⟩
  · exact φ.apply_symm_apply v ▸ (hφ _).2 (ker _ o)
  · rw [AddSubgroup.mem_comap, map_nsmul]
    exact exp _ ((hφ _).1 ((φ.apply_symm_apply v).symm ▸ o))

end PeriodLatticeRealization
