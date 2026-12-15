/- Reading edition
Shows that reducing subobjects modulo a prime through a block diagonal map is monotone,
preserves the top element, and is compatible with matrix images and intersections with
pullbacks.
-/

module
public import P.AuxiliaryBounds.S.SubspaceReductionAndMatrixMaps
public import P.ZeroEstimates.R.RegularRepresentationAlgebra

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P)

theorem map_mul_blockDiagonal_comm (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * blockDiagonalMatrix h.ω ι κ = blockDiagonalMatrix h.ω ι κ' * (reg2 h.ω t).map (Int.castRingHom (algClosureZMod P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : algClosureZMod P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, blockDiagonalMatrix, reg2, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem reduceSub_map_le (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.reduceSub2 ι S).map (t.map ι) ≤ h.reduceSub2 ι (S.map (toF t)) := by
  unfold reduceSub2
  rw [SubmoduleModel.Sub.map_map2, map_mul_blockDiagonal_comm, ← SubmoduleModel.Sub.map_map2]
  refine SubmoduleModel.Sub.map_mono2 _ (le_trans (h.A.red_shift_bounds P (reg2 h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
  rw [h.e_map, reg_toF_eq_map_intCast h.ω h.b h.b_eq]

theorem reduceSub_mono {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.reduceSub2 ι S ≤ h.reduceSub2 ι S' :=
  SubmoduleModel.Sub.map_mono2 _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem reduceSub_top : h.reduceSub2 ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold reduceSub2
  rw [map_top (h.e Unit), ArithmeticModel.red_top]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (algClosureZMod P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : algClosureZMod P)
  have hs : blockDiagonalMatrix h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [blockDiagonalMatrix, s, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, if_true,
      eq_self_iff_true, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (blockDiagonalMatrix h.ω ι Unit * s) := by
        rw [hs, SubmoduleModel.Sub.map_one2]
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (blockDiagonalMatrix h.ω ι Unit) := (SubmoduleModel.Sub.map_map2 _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (blockDiagonalMatrix h.ω ι Unit) := SubmoduleModel.Sub.map_mono2 _ le_top

theorem reduceSub_inf_comap_le (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.reduceSub2 ι (S ⊓ S'.comap2 (toF t)) ≤ h.reduceSub2 ι S ⊓ (h.reduceSub2 ι S').comap2 (t.map ι) := by
  refine le_inf (h.reduceSub_mono ι inf_le_left) ?_
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap2]
  exact le_trans (h.reduceSub_map_le ι t _) (h.reduceSub_mono ι (SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right))

end Ext

end ZeroEstimates.Field
