/- Reading edition
Shows that any finite subset of the special subalgebra is fixed pointwise by some smaller
open subgroup, and deduces a framework-level implication from the density hypothesis.
-/

import P.PureShimura.C.CyclotomicTwistedSpansAndCoboundaries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MainAssembly2.CoordinateAgreement
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : GaloisBanachAlgebraData p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem exists_open_fixing_finset (T : S.ThetaSpecialSetSpecification ζ A) {N : Subgroup S.G} (n : N ∈ S.𝒪) (s : Finset S.Λ) : (∀ w ∈ s, w ∈ A) →
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ w ∈ s, S.IsTrivialOn N' w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨N, n, le_rfl, nofun⟩
  | insert w s _ ih =>
    intro h
    obtain ⟨N₁, n₁, l, q⟩ := ih fun w u => h w (mem_insert_of_mem u)
    obtain ⟨N₂, n₂, q'⟩ := (T.scaleChain.2 w (h w (mem_insert_self _ _))).2
    obtain ⟨N₃, n₃, l'⟩ := (T.normal_of_mem N₁ n₁).2.2.1 N₂ n₂
    exact ⟨N₃, n₃, fun g u => l (l' u).1, forall_mem_insert _ _ _ |>.2 ⟨fun g u => q' g (l' u).2, fun w v g u => q w v g (l' u).1⟩⟩

theorem descent_statement_of_density : DecompositionFromPowerApproximation := fun param p _ S ζ A _ T N n => by
  classical
  have hDen := den param T.odd
  obtain ⟨m, a, b, α, h1, h2, -⟩ := T.bas N n
  obtain ⟨N₀, n₀, z⟩ := T.ratIndicator 2⁻¹ (by norm_num)
  obtain ⟨N₁, n₁, l₁⟩ := (T.normal_of_mem N n).2.2.1 N₀ n₀
  have ha := fun i => h1 (a i) (.inr ⟨i, .inl rfl⟩)
  have hb := fun i => h1 (b i) (.inr ⟨i, .inr rfl⟩)
  obtain ⟨N', n', l, q⟩ := exists_open_fixing_finset T n₁ (univ.image a ∪ univ.image b) fun w u => by
    rcases mem_union.1 u with u | u <;> obtain ⟨i, -, rfl⟩ := mem_image.1 u
    exacts [(ha i).1, (hb i).1]
  obtain ⟨_, t1, t2, hNSpec⟩ := averaging_properties_of_open T n
  refine ⟨N', n', fun g u => (l₁ (l u)).1, fun γ u z0 x f => ?_⟩
  have hNormLt : ‖S.z γ‖ < 1 := (z γ (l₁ (l u)).2).trans_lt (by norm_num)
  have hFixA : ∀ i, S.a γ (a i) = a i := fun i => q _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) γ u
  have hFixB : ∀ i, S.a γ (b i) = b i := fun i => q _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))) γ u
  have e : x = ∑ i, a i * translateWitt N (b i * x) := by
    simp only [t1, mul_sum, map_mul, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, fun c : S.χ.ker ⧸ N.subgroupOf S.χ.ker => h2 _ c.out.2]
    have k : ∀ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, c.out.1 ∈ N ↔ ((1 : S.χ.ker) : _ ⧸ N.subgroupOf S.χ.ker) = c := fun c => by
      conv_rhs => rw [← c.out_eq', ← QuotientGroup.mk, QuotientGroup.eq, inv_one, one_mul]
      rfl
    simp only [k, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [act_quotient_out_eq f]
    exact (leading_block_matrix_bound x).symm
  have f' := fun i => hNSpec _ (isTrivialOn_mul (hb i).2.1 f)
  refine ⟨?_, fun h => ?_, fun h g v w => perm_apply_eq_of_fixes_torsion T hDen hNormLt z0 (.inl n) (l₁ (l u)).1 f h v w⟩
  · choose c y c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor using fun i => exists_decomposition_fixed_coboundary T hDen hNormLt z0 (f' i).1
    have k : ∀ c : Fin m → S.Λ, (∀ i, ‖c i‖ ≤ p ^ 3 * ‖translateWitt N (b i * x)‖) → ‖∑ i, a i * c i‖ ≤ p ^ 5 * ‖x‖ := fun c h =>
      norm_sum_le_of_ultrametric2 (by positivity) fun i => (norm_mul_le _ _).trans ((mul_le_mul (ha i).2.2 ((h i).trans (mul_le_mul_of_nonneg_left
        ((t2 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb i).2.2 (norm_nonneg _)))) (by positivity)))
        (norm_nonneg _) prime_pos2.le).trans_eq (by ring))
    refine ⟨_, _, fun g v => (map_sum _ _ _).trans (sum_congr rfl fun i _ => isTrivialOn_mul (ha i).2.1 (fun g v => c1 i g v.2) g v),
      (map_sum _ _ _).trans (sum_congr rfl fun i _ => by rw [map_mul, hFixA, c2]), e.trans ?_, k c slotLabels, k y widthFactor⟩
    rw [map_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [finiteness_branch_of_auxiliary_results i, map_mul, hFixA]; ring
  · have g1 : S.IsTrivialOn (N ⊓ S.χ.ker) (S.a γ x - x) := fun g v => by
      rw [map_sub, f g v, ← action_mul_apply2, show g * γ = γ * (γ⁻¹ * g * γ) by group, action_mul_apply2,
        f _ ⟨(T.normal_of_mem N n).1.conj_mem' _ v.1 _, (MonoidHom.normal_ker _).conj_mem' _ v.2 _⟩]
    have k : ∀ i, S.a γ (translateWitt N (b i * x)) - translateWitt N (b i * x) = translateWitt N (b i * (S.a γ x - x)) := fun i => by
      rw [(f' i).2 γ (l₁ (l u)).1, map_mul, hFixB, t1, t1, t1, ← sum_sub_distrib]
      simp only [mul_sub, map_sub]
    rw [e, map_sum]
    exact sum_congr rfl fun i _ => by
      rw [map_mul, hFixA, eq_of_coboundary_fixed T hDen hNormLt z0 (f' i).1 (by rw [k, (hNSpec _ (isTrivialOn_mul (hb i).2.1 g1)).2 γ (l₁ (l u)).1, map_mul, hFixB, h])]

end PureShimura2.MainAssembly2.CoordinateAgreement
