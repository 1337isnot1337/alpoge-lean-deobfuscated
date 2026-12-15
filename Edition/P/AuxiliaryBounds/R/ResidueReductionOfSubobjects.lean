/- Reading edition
Shows that reducing subobjects modulo a chosen prime preserves dimension and is compatible
with matrix images and preimages, assembling these facts into a reduction structure built
from idempotent lifting data.
-/

module
public import P.AuxiliaryBounds.R.ResidueLiftOfSubobjectsViaIdempotents
public import P.AuxiliaryBounds.R.ReductionOfSubobjectsModuloPrimes
public import P.AuxiliaryBounds.I.IdempotentLiftsAtPrimeIdeals
public import P.AuxiliaryBounds.L.LocalIdempotentDimensionBound
public import P.Auxiliary.S.SaturatedSubobjectLattice

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : Place2 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (placeData : ScalarStableDescent (h.A.pl p.1.P).T h.ω p.1.P p.1.kernelIdeal2 u f)

theorem dim_reduceSub_eq {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    FiniteRankModel.size2 (M := (h.A.res p.1.P).M) (h.reduceSub2 p.1.ι S) = FiniteRankModel.size2 S := by
  haveI : p.1.kernelIdeal2.IsPrime := RingHom.ker_isPrime p.1.ι
  obtain ⟨d⟩ := PrimeIdempotentData.nonempty_of_card_le2 h p.2 p.1.kernelIdeal2 (natCast_mem_ker p.1.ι)
  have e1 := LocalSplitting.dim_bound_of_local_idempotents h p d.placeData d.ε d.hε d.hkAux4 d.hε0 d.hu d.hu' d.hcard
    (1 : Matrix κ κ (𝓞 L)) S
  rw [Matrix.map_one _ (map_zero _) (map_one _), SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2,
    OrderIso.apply_symm_apply] at e1
  rw [e1]
  exact (h.lift_sub_saturated_rate_eq_dim p d.placeData d.ε d.hε d.hkAux4 d.hε0 d.hu d.hu' d.hcard S).2

theorem reduce_map_preimage_dim (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    FiniteRankModel.size2 (M := (h.A.res p.1.P).M) ((h.reduceSub2 p.1.ι S).map (t.map p.1.ι)) =
      placeData.T'.growthRate (placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t)) := by
  exact LocalSplitting.dim_bound_of_local_idempotents h p placeData ε hε hkAux4 hε0 hu hu' hcard t S

theorem reduce_map_image_rel_le (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.res p.1.P).M.rel (h.reduceSub2 p.1.ι (S.map (toF t))) ((h.reduceSub2 p.1.ι S).map (t.map p.1.ι)) ≤
      placeData.T'.rel (h.liftSub p placeData (S.map (toF t))) (placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t)) := by
  set Y := h.reduceSub2 p.1.ι (S.map (toF t)) with hYDef
  set Z := (h.reduceSub2 p.1.ι S).map (t.map p.1.ι) with blockMatrix
  set B' := h.liftSub p placeData (S.map (toF t)) with hB'
  set X := placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t) with hLiftEq
  have hZLeY : Z ≤ Y := h.map_reduceSub_le_reduceSub_map p.1.ι p.2 t S
  have hRelAdd := (h.A.res p.1.P).M.rel_add (bot_le : (⊥ : (h.A.res p.1.P).M.toSubmoduleModel.Sub κ') ≤ Z) hZLeY
  have hRelYZNeTop : (h.A.res p.1.P).M.rel Y Z ≠ ⊤ := FiniteRankModel.rel_ne_top Y Z
  have hRelZBotNeTop : (h.A.res p.1.P).M.rel Z ⊥ ≠ ⊤ := FiniteRankModel.rel_ne_top Z ⊥
  have hDimYAdd : FiniteRankModel.size2 (M := (h.A.res p.1.P).M) Y = ((h.A.res p.1.P).M.rel Y Z).toReal +
      FiniteRankModel.size2 (M := (h.A.res p.1.P).M) Z := by
    change ((h.A.res p.1.P).M.rel Y ⊥).toReal = _ + ((h.A.res p.1.P).M.rel Z ⊥).toReal
    rw [hRelAdd, ENNReal.toReal_add hRelYZNeTop hRelZBotNeTop]
  have hY : FiniteRankModel.size2 (M := (h.A.res p.1.P).M) Y = placeData.T'.growthRate B' := by
    rw [hYDef, h.dim_reduceSub_eq p (S.map (toF t))]
    exact (h.lift_sub_saturated_rate_eq_dim p placeData ε hε hkAux4 hε0 hu hu' hcard (S.map (toF t))).2.symm
  have hDimZEq : FiniteRankModel.size2 (M := (h.A.res p.1.P).M) Z = placeData.T'.growthRate X :=
    LocalSplitting.dim_bound_of_local_idempotents h p placeData ε hε hkAux4 hε0 hu hu' hcard t S
  have hXC : X ∈ placeData.T'.C κ' := placeData.weight5 t _ (h.lift_sub_saturated_rate_eq_dim p placeData ε hε hkAux4 hε0 hu hu' hcard S).1.1
  have hcf : placeData.T'.rel X (placeData.T'.scale2 1 (placeData.T'.o.pow κ')) ≠ ⊤ := SubmodulePresentations.rel_tensor_pow_ne_top hXC 1
  have hTensorAux := MeasuredSystem.rel_triangle _ B' X (placeData.T'.scale2 1 (placeData.T'.o.pow κ'))
  by_cases hb : placeData.T'.rel B' X = ⊤
  · rw [hb]; exact le_top
  rw [← ENNReal.toReal_le_toReal hRelYZNeTop hb]
  have h1 : placeData.T'.growthRate B' ≤ (placeData.T'.rel B' X).toReal + placeData.T'.growthRate X := by
    unfold Closed2.growthRate
    rw [← ENNReal.toReal_add hb hcf]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hcf⟩) hTensorAux
  linarith

theorem reduceSub_decEq_irrel {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P) {κ : Type} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (S : h.W.M.Sub κ) : (letI := i₁; h.reduceSub2 ι S) = (letI := i₂; h.reduceSub2 ι S) := by
  cases Subsingleton.elim i₁ i₂
  rfl

def reductionMapData (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) : ReductionData6 (h.frobeniusLiftData p placeData ε hε hkAux4 hε0 hu hu' hcard) p.1.ι (h.A.res p.1.P).M where
  ker := rfl
  residueMass := (h.A.res p.1.P).mass
  red {κ} _ := by
    classical
    exact ⟨h.reduceSub2 p.1.ι, fun _ _ hS => h.reduceSub_mono p.1.ι hS⟩
  dim_red S := by
    classical
    exact h.dim_reduceSub_eq p S
  red_top := (h.reduceSub_decEq_irrel p.1.ι _ _ ⊤).trans (h.reduceSub_top p.1.ι)
  red_add S S' := by
    classical
    exact (h.reduceSub_decEq_irrel p.1.ι _ _ _).trans (h.reduceSub_blockSum2 p.1.ι p.2 S S')
  red_shift_bounds t S := by
    classical
    exact h.map_reduceSub_le_reduceSub_map p.1.ι p.2 t S
  mapImage t S := by
    classical
    exact h.reduce_map_image_rel_le p placeData ε hε hkAux4 hε0 hu hu' hcard t S
  mapPreimage t S := by
    classical
    exact h.reduce_map_preimage_dim p placeData ε hε hkAux4 hε0 hu hu' hcard t S

end Ext

end ZeroEstimates.Field
