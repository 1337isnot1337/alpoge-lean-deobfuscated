/- Reading edition
Bounds dimensions of subspaces using sequences ε approximating local idempotents at a
prime ideal, together with complementary sequences 1 − ε, in a field extension.
-/

module
public import P.AuxiliaryBounds.R.ResidueLiftOfSubobjectsViaIdempotents
public import P.AuxiliaryBounds.E.EmbeddingBlockDimensionTransfer
public import P.AuxiliaryBounds.R.ReductionOfSubobjectsModuloPrimes
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius
public import P.ZeroEstimates.F.FrobeniusLiftGrowthUnderIntegerMaps
public import P.ZeroEstimates.F.FrobeniusInvariantKernelFiberSum
public import P.AuxiliaryBounds.I.IdempotentRegularRepresentationFiltrations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field.LocalSplitting
open AuxiliaryTheory ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : Place2 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (placeData : ScalarStableDescent (h.A.pl p.1.P).T h.ω p.1.P p.1.kernelIdeal2 u f)

theorem dim_bound_of_local_idempotents (ε : ℕ → 𝓞 L) (hε : IsApproxIdempotentSeq p.1.P ε) (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ p.1.kernelIdeal2 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ p.1.kernelIdeal2 →
      ε N ∈ ideal2 ^ N)
    (hu : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentFamily2 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.kernelIdeal2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    FiniteRankModel.size2 (M := (h.A.res p.1.P).M) ((h.reduceSub2 p.1.ι S).map (t.map p.1.ι)) =
      placeData.T'.growthRate (placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t)) := by
  classical
  have hfin : Finite (𝓞 L →+* algClosureZMod p.1.P) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_hom_algClosure_eq_finrank (L := L) (p.1.P : ℕ) p.2]
    exact Module.finrank_pos.ne'
  letI : Fintype (𝓞 L →+* algClosureZMod p.1.P) := Fintype.ofFinite _
  have hsum := h.sum_dim_embeddings_map_reg p.2 Finset.univ (fun ι => Finset.mem_univ ι) (ε 1 • t) S
  have hres := ZeroEstimates.dim_growth_frobenius_map_comparison (A := h.A) p.1.P (reg2 h.ω (ε 1 • t)) (h.e κ S)
  have hFieldEstimate := ZeroEstimates.Field.IdempotentSplitting.growthRate_frobeniusLift_eq_degree_mul h p placeData ε hε hkAux4 hε0 hu hu' hcard t S
  have hMappedSmulDimEq : ∀ ι : 𝓞 L →+* algClosureZMod p.1.P,
      FiniteRankModel.size2 (M := (h.A.res p.1.P).M) ((h.reduceSub2 ι S).map ((ε 1 • t).map ι)) =
        if RingHom.ker ι = RingHom.ker p.1.ι then
          FiniteRankModel.size2 (M := (h.A.res p.1.P).M) ((h.reduceSub2 ι S).map (t.map ι)) else 0 := by
    intro ι
    split_ifs with hk
    · have hMapEpsOneEqOne : ι (ε 1) = 1 := by
        have h1 : ε 1 - 1 ∈ RingHom.ker ι := by
          rw [hk]
          have h2 := hkAux4 1
          rw [pow_one] at h2
          exact h2
        rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
      have hm : (ε 1 • t).map ι = t.map ι := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, hMapEpsOneEqOne]
      rw [hm]
    · have hMapEpsOneEqZero : ι (ε 1) = 0 := by
        have h0 := hε0 1 (RingHom.ker ι) (RingHom.ker_isPrime ι) (natCast_mem_ker ι) hk
        rwa [pow_one, RingHom.mem_ker] at h0
      have hm : (ε 1 • t).map ι = 0 := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, hMapEpsOneEqZero]
      rw [hm, SubmoduleModel.Sub.map_zero2]
      exact FiniteRankModel.dim_bot
  have hEmbeddingSum := ZeroEstimates.Field.FrobeniusKernelFibers.sum_same_kernel_eq_degree_mul Finset.univ (fun ι => Finset.mem_univ ι) p.1.ι hcard
    (fun ι => FiniteRankModel.size2 (M := (h.A.res p.1.P).M) ((h.reduceSub2 ι S).map (t.map ι)))
    (fun ι₁ ι₂ h12 => h.dim_frobenius_twist_eq ι₁ ι₂ h12 t S)
  rw [Finset.sum_filter] at hEmbeddingSum
  simp_rw [← hMappedSmulDimEq] at hEmbeddingSum
  have hFMulMappedDimEq : (f : ℝ) * FiniteRankModel.size2 (M := (h.A.res p.1.P).M) ((h.reduceSub2 p.1.ι S).map (t.map p.1.ι)) =
      (f : ℝ) * placeData.T'.growthRate (placeData.iso κ' (((placeData.iso κ).symm (h.liftSub p placeData S)).map t)) := by
    rw [← hEmbeddingSum, hsum, ← hFieldEstimate]
    exact hres
  have hf : (f : ℝ) ≠ 0 := by
    intro hCastFZero
    have hFZero : f = 0 := by exact_mod_cast hCastFZero
    rw [hFZero, pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    have h1 : (1 : 𝓞 L) ∈ p.1.kernelIdeal2 := hsub ▸ Submodule.mem_top
    simp [Pair.kernelIdeal2, RingHom.mem_ker] at h1
  exact mul_left_cancel₀ hf hFMulMappedDimEq

end ZeroEstimates.Field.LocalSplitting
