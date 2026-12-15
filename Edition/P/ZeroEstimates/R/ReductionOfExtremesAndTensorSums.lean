/- Reading edition
Uses dimension rigidity to show that reduction preserves top and bottom, then establishes
a comap inclusion and compatibility with indexed tensor sums.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroEstimates.Field.ReductionData6
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem eq_of_le_of_dim_eq2 {K : Type} [CommRing K] {N : FiniteRankModel.{0} K} {ρ : Type} [Fintype ρ] {A C : N.Sub ρ}
    (h : A ≤ C) (hl : FiniteRankModel.size2 A = FiniteRankModel.size2 C) : A = C := by
  rcases h.lt_or_eq with hlt | heq
  · exact absurd hl (FiniteRankModel.dim_strictMono hlt).ne
  · exact heq

theorem red_top2 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply eq_of_le_of_dim_eq2 le_top
  rw [Z.dim_red, FiniteRankModel.dim_top, FiniteRankModel.dim_top, B.mass_eq_one, Z.residueMass]

theorem red_bot2 : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply eq_of_le_of_dim_eq2 bot_le
  rw [Z.dim_red, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot]

theorem red_inf_comap_le (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.comap2 (toF t)) ≤ (Z.red S).comap2 (t.map ι) := by
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap2]
  exact (Z.red_shift_bounds t _).trans (Z.red.monotone (SubmoduleModel.Sub.map_le_iff_le_comap2.2 le_rfl))

theorem red_sigmaTensor {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (LocalModels.productSub U) = LocalModels.productSub fun j => Z.red (U j) := by
  classical
  have hle : Z.red (LocalModels.productSub U) ≤ LocalModels.productSub fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let e : Matrix Unit J O := fun _ i => if i = j then 1 else 0
    have hF : (fun (_ : Unit) (i : J) => if i = j then (1 : 𝔽) else 0) = toF e := by
      funext a i
      show (if i = j then (1 : 𝔽) else 0) = algebraMap O 𝔽 (if i = j then 1 else 0)
      split_ifs <;> simp
    have hK : (fun (_ : Unit) (i : J) => if i = j then (1 : algClosureZMod P) else 0) = e.map ι := by
      funext a i
      show (if i = j then (1 : algClosureZMod P) else 0) = ι (if i = j then 1 else 0)
      split_ifs <;> simp
    have h1 : LocalModels.productSub U ≤ (U j).comap2 (toF e) := by
      rw [← hF]
      exact iInf_le (fun j' => (U j').comap2 fun (_ : Unit) (i : J) => if i = j' then (1 : 𝔽) else 0) j
    rw [hK]
    exact (Z.red.monotone h1).trans (red_inf_comap_le Z e (U j))
  apply eq_of_le_of_dim_eq2 hle
  rw [Z.dim_red, LocalModels.rank_sigmaTensor, LocalModels.rank_sigmaTensor]
  exact Finset.sum_congr rfl fun j _ => (Z.dim_red (U j)).symm

end ZeroEstimates.Field.ReductionData6
