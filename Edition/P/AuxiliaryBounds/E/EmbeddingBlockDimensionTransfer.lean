/- Reading edition
Relates block diagonal embedding matrices with regular representations of scalar and
general matrices, shows scalar stability is preserved, and compares dimension sums over
embeddings into the algebraic closure, including Frobenius twists.
-/

module
public import P.AuxiliaryBounds.S.SubspaceReductionAndMatrixMaps
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

theorem _root_.ZeroEstimates.Field.map_scalar_le2 {R : Type} [CommRing R] {M : SubmoduleModel R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
  rw [SubmoduleModel.Sub.le_iff_pointwise, SubmoduleModel.Sub.val_map]
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact A.1.smul_mem c hx

theorem blockDiagonal_intertwines_reg (ι : 𝓞 L →+* algClosureZMod P) (t : Matrix κ' κ (𝓞 L)) :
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

theorem blockDiagonal_mul_scalar_reg (ι : 𝓞 L →+* algClosureZMod P) (a : 𝓞 L) :
    blockDiagonalMatrix h.ω ι κ * (reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algClosureZMod P)) =
      ι a • blockDiagonalMatrix h.ω ι κ := by
  rw [← blockDiagonal_intertwines_reg]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (algClosureZMod P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [this, Matrix.smul_mul, Matrix.one_mul]

theorem red_map_scalar_le (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algClosureZMod P))) ≤
      h.A.red P (h.e κ S) := by
  refine le_trans (h.A.red_shift_bounds P (reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : intMatrixCast ℚ (reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = reg2 h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (reg_toF_eq_map_intCast h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact map_scalar_le2 _ _

theorem map_reg_preserves_scalar_stable {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algClosureZMod P))) ≤ X)
    (t : Matrix κ' κ (𝓞 L)) (a : 𝓞 L) :
    (X.map ((reg2 h.ω t).map (Int.castRingHom (algClosureZMod P)))).map
        ((reg2 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algClosureZMod P))) ≤
      X.map ((reg2 h.ω t).map (Int.castRingHom (algClosureZMod P))) := by
  have hc : (reg2 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algClosureZMod P)) *
      (reg2 h.ω t).map (Int.castRingHom (algClosureZMod P)) =
      (reg2 h.ω t).map (Int.castRingHom (algClosureZMod P)) *
        (reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (algClosureZMod P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← reg_mul, ← reg_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [SubmoduleModel.Sub.map_map2, hc, ← SubmoduleModel.Sub.map_map2]
  exact SubmoduleModel.Sub.map_mono2 _ (hX a)

open Classical in
theorem exists_inverse_embedding_matrix (hP : Good L P) (s : Finset (𝓞 L →+* algClosureZMod P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (algClosureZMod P),
      (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = 1 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (algClosureZMod P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (linearIndependent_hom_on_basis (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      card_hom_algClosure_eq_finrank (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let evalMatrix : Matrix s s (algClosureZMod P) := (Matrix.of fun (ι : s) j => ι.1 (h.ω j)).submatrix id eqv.symm
  have hVs : IsUnit evalMatrix := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (algClosureZMod P) (algClosureZMod P) eqv.symm).toLinearMap (LinearEquiv.ker _)
  have hEvalDetUnit : IsUnit evalMatrix.det := (Matrix.isUnit_iff_isUnit_det evalMatrix).mp hVs
  have hV : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = evalMatrix.submatrix id eqv := by
    ext ι j
    simp [evalMatrix]
  refine ⟨evalMatrix⁻¹.submatrix eqv id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, Matrix.mul_nonsing_inv _ hEvalDetUnit, Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ hEvalDetUnit,
      Matrix.submatrix_one_equiv]

theorem sum_dim_over_embeddings_scalar_stable (hP : Good L P) (s : Finset (𝓞 L →+* algClosureZMod P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((reg2 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algClosureZMod P))) ≤ Y) :
    ∑ ι ∈ s, FiniteRankModel.size2 (M := (h.A.res P).M) (Y.map (blockDiagonalMatrix h.ω ι κ')) = FiniteRankModel.size2 (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.exists_inverse_embedding_matrix hP s hs
  let blockEval : Matrix (κ' × s) (κ' × h.D) (algClosureZMod P) :=
    (1 : Matrix κ' κ' (algClosureZMod P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  let blockInverse : Matrix (κ' × h.D) (κ' × s) (algClosureZMod P) := (1 : Matrix κ' κ' (algClosureZMod P)) ⊗ₖ W
  have hBlockInverseMulEval : blockInverse * blockEval = 1 := by
    simp only [blockInverse, blockEval]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have hBlockEvalEntry : ∀ (p : κ' × s) q, blockEval p q = blockDiagonalMatrix h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [blockEval, blockDiagonalMatrix, hk]
  have hlg : FiniteRankModel.size2 (M := (h.A.res P).M) (Y.map blockEval) = FiniteRankModel.size2 (M := (h.A.res P).M) Y := by
    refine le_antisymm (FiniteRankModel.dim_map_le _ _) ?_
    calc FiniteRankModel.size2 (M := (h.A.res P).M) Y = FiniteRankModel.size2 (M := (h.A.res P).M) ((Y.map blockEval).map blockInverse) := by
          rw [SubmoduleModel.Sub.map_map2, hBlockInverseMulEval, SubmoduleModel.Sub.map_one2]
      _ ≤ _ := FiniteRankModel.dim_map_le _ _
  have hDualSumEq : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map blockEval = SubmoduleModel.Sub.stack fun ι : s => Y.map (blockDiagonalMatrix h.ω ι.1 κ') := by
    apply SubmoduleModel.Sub.ext
    intro y
    rw [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_pi2]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      rw [SubmoduleModel.Sub.mem_map2]
      refine ⟨x, hx, ?_⟩
      funext k
      simp only [arithmeticAction_apply, hBlockEvalEntry]
    · intro hy
      choose xs hxs hxy using fun ι : s => SubmoduleModel.Sub.mem_map2.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (algClosureZMod P) := fun j =>
        (reg2 h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (algClosureZMod P))
      refine ⟨∑ ι : s, ∑ j, W j ι • act2 _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact SubmoduleModel.Sub.le_iff_pointwise.mp (hY (h.ω j)) (SubmoduleModel.Sub.mem_map2.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have hBlockEvalMulREntry : ∀ j (p : κ' × s) q, (blockEval * R j) p q = p.2.1 (h.ω j) * blockDiagonalMatrix h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.blockDiagonal_mul_scalar_reg (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp only [hBlockEvalEntry, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, act2 _ blockEval (act2 _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • act2 _ (blockDiagonalMatrix h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [arithmeticAction_comp_apply, arithmeticAction_apply, arithmeticAction_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hBlockEvalMulREntry, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp only [← Finset.sum_smul, hDualSumEq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, FiniteRankModel.dim_prod]
  exact (Finset.sum_coe_sort s fun ι => FiniteRankModel.size2 (M := (h.A.res P).M) (Y.map (blockDiagonalMatrix h.ω ι κ'))).symm

theorem sum_dim_embeddings_map_reg (hP : Good L P) (s : Finset (𝓞 L →+* algClosureZMod P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, FiniteRankModel.size2 (M := (h.A.res P).M) ((h.reduceSub2 ι S).map (t.map ι)) =
      FiniteRankModel.size2 (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((reg2 h.ω t).map (Int.castRingHom (algClosureZMod P)))) := by
  have hY := h.map_reg_preserves_scalar_stable (P := P) (h.red_map_scalar_le (P := P) S) t
  rw [← h.sum_dim_over_embeddings_scalar_stable hP s hs _ hY]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold reduceSub2
  rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, blockDiagonal_intertwines_reg]

theorem dim_frobenius_twist_eq (ι ι' : 𝓞 L →+* algClosureZMod P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    FiniteRankModel.size2 (M := (h.A.res P).M) ((h.reduceSub2 ι' S).map (t.map ι')) =
      FiniteRankModel.size2 (M := (h.A.res P).M) ((h.reduceSub2 ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (algClosureZMod P) (P : ℕ) := ExpChar.prime P.2
  have hfr : ∀ x : algClosureZMod P, x ^ (P : ℕ) = frobenius (algClosureZMod P) (P : ℕ) x := fun x => by rw [frobenius_def]
  have e1 : t.map ι' = (t.map ι).map (frobenius (algClosureZMod P) (P : ℕ)) := by
    ext i j
    simp [hι, hfr]
  have e2 : blockDiagonalMatrix h.ω ι' κ = (blockDiagonalMatrix h.ω ι κ).map (frobenius (algClosureZMod P) (P : ℕ)) := by
    ext k p
    simp only [blockDiagonalMatrix, Matrix.map_apply]
    split_ifs <;> simp [hι, hfr]
  have key : t.map ι' * blockDiagonalMatrix h.ω ι' κ = (t.map ι * blockDiagonalMatrix h.ω ι κ).map fun x => x ^ (P : ℕ) := by
    rw [e1, e2, ← Matrix.map_mul]
    congr 1
  unfold reduceSub2
  rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, key]
  exact h.frob P _ _

end Ext

end ZeroEstimates.Field
