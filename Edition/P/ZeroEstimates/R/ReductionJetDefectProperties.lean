/- Reading edition
Proves that reduction preserves mass, top, and bottom submodules on finite indices, that
jet spans commute with truncation, and that the resulting jet defect is nonnegative,
monotone in order, and zero on constant families.
-/

module
public import P.ZeroEstimates.R.ReducedJetSpanConvergence

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem mass_eq2 (Z : ReductionData6 B ι R) : R.mass2 = M.mass2 := by
  have h := Z.dim_red (⊤ : M.Sub Unit)
  rw [Z.red_top] at h
  exact h

theorem red_top_fin (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := FiniteRankModel.dim_strictMono hlt
  rw [Z.dim_red, FiniteRankModel.dim_top, FiniteRankModel.dim_top, mass_eq2 Z] at h
  exact lt_irrefl _ h

theorem red_bot_fin (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := FiniteRankModel.dim_strictMono hlt
  rw [Z.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot] at h
  exact lt_irrefl _ h

theorem map_trunc_jetSpanSup (𝔟 : SaturatedFamily M) (x : OnePoint (algClosureZMod P)) (q : ℕ) :
    (Z.reducedJetSpace2 𝔟 x (q + 1)).map (trunc (algClosureZMod P) q (q + 1)) = Z.reducedJetSpace2 𝔟 x q := by
  have hTruncMul : ∀ e, trunc (algClosureZMod P) q (q + 1) * trunc (algClosureZMod P) (q + 1) e = trunc (algClosureZMod P) q e := by
    intro e
    ext i j
    simp only [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · have hn : (i : ℕ) < q + 1 := by omega
      rw [Finset.sum_eq_single ⟨i, hn⟩]
      · simp [hij]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (i : ℕ) = k
      · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
        simp [this]
      · simp [hk]
  unfold reducedJetSpace2
  rw [FiniteRankModel.map_iSup2]
  refine iSup_congr fun e => ?_
  rw [SubmoduleModel.Sub.map_map2]
  unfold truncInvSymPow
  rw [← Matrix.mul_assoc, hTruncMul]

theorem local_defect_nonneg {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (x : OnePoint (algClosureZMod P)) (q : ℕ) : 0 ≤ Z.localDefect2 𝔟 x q := by
  have hg : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have h1 := FiniteRankModel.dim_strictMono.monotone (Z.reduced_jet_space_le_saturated_jet_space h x q)
  rw [(Z.reducedSaturatedFamily 𝔟).val_jet hg q, (Z.reduced_saturated_family_spec h).2.1] at h1
  unfold localDefect2
  linarith

theorem local_defect_monotone {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (x : OnePoint (algClosureZMod P)) : Monotone fun q => Z.localDefect2 𝔟 x q := by
  have hg : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := FiniteRankModel.dim_eq_map_add_ker (trunc (algClosureZMod P) q (q + 1)) (Z.reducedJetSpace2 𝔟 x (q + 1))
  rw [Z.map_trunc_jetSpanSup] at hsplit
  have hIndexJ := FiniteRankModel.dim_eq_map_add_ker (trunc (algClosureZMod P) q (q + 1)) ((Z.reducedSaturatedFamily 𝔟).jets (chartMatrix x) (q + 1))
  rw [(Z.reducedSaturatedFamily 𝔟).map_trunc_jets hg (Nat.le_succ q), (Z.reducedSaturatedFamily 𝔟).val_jet hg, (Z.reducedSaturatedFamily 𝔟).val_jet hg,
    (Z.reduced_saturated_family_spec h).2.1] at hIndexJ
  have hk := FiniteRankModel.dim_strictMono.monotone
    (inf_le_inf_right (SubmoduleModel.Sub.comap2 (trunc (algClosureZMod P) q (q + 1)) ⊥) (Z.reduced_jet_space_le_saturated_jet_space h x (q + 1)))
  push_cast at hIndexJ
  show Z.localDefect2 𝔟 x q ≤ Z.localDefect2 𝔟 x (q + 1)
  unfold localDefect2
  push_cast
  linarith

theorem local_defect_const_top (x : OnePoint (algClosureZMod P)) (q : ℕ) : Z.localDefect2 (SaturatedFamily.const (⊤ : M.Sub Unit)) x q = 0 := by
  have hu := isUnit_iff_ne_zero.2
    (det_symPowMatrix_ne_zero (by rw [det_chartMatrix]; exact one_ne_zero : (chartMatrix x).det ≠ 0) q)
  have hF : Z.reducedGradedFamily (SaturatedFamily.const (⊤ : M.Sub Unit)) q = ⊤ := by
    simp only [reducedGradedFamily, SaturatedFamily.const_top_apply, red_top_fin]
  have hTruncSelf : trunc (algClosureZMod P) q q = 1 := by
    ext i j
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have hIndexJ : Z.reducedJetSpace2 (SaturatedFamily.const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF]
    unfold truncInvSymPow
    rw [← SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      SubmoduleModel.Sub.comap_top2, hTruncSelf, SubmoduleModel.Sub.map_one2]
  unfold localDefect2
  rw [hIndexJ, FiniteRankModel.dim_top, SaturatedFamily.growthRate_const, FiniteRankModel.dim_top, mass_eq2 Z]
  simp

theorem local_defect_const_bot (x : OnePoint (algClosureZMod P)) (q : ℕ) : Z.localDefect2 (SaturatedFamily.const (⊥ : M.Sub Unit)) x q = 0 := by
  have hIndexJ : Z.reducedJetSpace2 (SaturatedFamily.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [reducedGradedFamily, SaturatedFamily.const_bot_apply, red_bot_fin, SubmoduleModel.Sub.map_bot2]
  unfold localDefect2
  rw [hIndexJ, SaturatedFamily.growthRate_const]
  simp [FiniteRankModel.dim_bot]

end ReductionData6

end ZeroEstimates.Field
