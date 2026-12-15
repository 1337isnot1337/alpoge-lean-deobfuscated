/- Reading edition
Shows extension of scalars along a number field basis preserves bottom, meets, joins,
images, preimages, dimension, distance, and generatedness of subobjects, with generated
subobjects dense in the extension.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.ZeroEstimates.R.RegularRepresentationAlgebra

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

section BasisBounds
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem reg_map_algebraMap_apply (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    reg2 b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [reg2, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem arithmeticAction_reg_algebraMap [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    act2 W (reg2 b (t.map (algebraMap ℚ L))) y (k, d) = act2 W t (fun i => y (i, d)) k := by
  rw [arithmeticAction_apply, arithmeticAction_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [reg_map_algebraMap_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end BasisBounds

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : SubmoduleModel.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem stack_map_reg_algebraMap (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (SubmoduleModel.Sub.stack fun _ : D => U).map (reg2 b (t.map (algebraMap ℚ L))) = SubmoduleModel.Sub.stack fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (SubmoduleModel.Sub.stack fun _ : D => U).1.map (act2 M.W _) ↔ x ∈ (SubmoduleModel.Sub.stack fun _ : D => U.map t).1
  rw [Submodule.mem_map, SubmoduleModel.Sub.mem_pi2]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [SubmoduleModel.Sub.mem_pi2] at hy
    have h : (fun k => act2 M.W (reg2 b (t.map (algebraMap ℚ L))) y (k, d)) = act2 M.W t (fun i => y (i, d)) :=
      funext fun k => arithmeticAction_reg_algebraMap b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, SubmoduleModel.Sub.mem_pi2.2 fun d => hz d, ?_⟩
    funext p
    rw [arithmeticAction_reg_algebraMap]
    exact congrFun (hzx p.2) p.1

theorem stack_comap_reg_algebraMap (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SubmoduleModel.Sub.stack fun _ : D => B).comap2 (reg2 b (t.map (algebraMap ℚ L))) = SubmoduleModel.Sub.stack fun _ : D => B.comap2 t := by
  apply Subtype.ext
  ext x
  change act2 M.W _ x ∈ (SubmoduleModel.Sub.stack fun _ : D => B).1 ↔ x ∈ (SubmoduleModel.Sub.stack fun _ : D => B.comap2 t).1
  rw [SubmoduleModel.Sub.mem_pi2, SubmoduleModel.Sub.mem_pi2]
  refine forall_congr' fun d => ?_
  have h : (fun k => act2 M.W (reg2 b (t.map (algebraMap ℚ L))) x (k, d)) = act2 M.W t (fun i => x (i, d)) :=
    funext fun k => arithmeticAction_reg_algebraMap b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
theorem arithmeticAction_reg_basisColumn_eq_sum {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    act2 W (reg2 b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, act2 W (reg2 b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, arithmeticAction_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [arithmeticAction_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [reg2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem ext_bot : DimensionMeasure.ext κ ⊥ = ⊥ := by
  apply DimensionMeasure.e_inj κ
  rw [DimensionMeasure.cellMap, SubmoduleModel.Sub.pi_bot, map_bot]

theorem ext_inf3 (U V : A.M.Sub κ) : DimensionMeasure.ext κ (U ⊓ V) = DimensionMeasure.ext κ U ⊓ DimensionMeasure.ext κ V := by
  apply DimensionMeasure.e_inj κ
  rw [DimensionMeasure.cellMap, map_inf, DimensionMeasure.cellMap, DimensionMeasure.cellMap]
  exact SubmoduleModel.Sub.pi_inf (fun _ => U) (fun _ => V)

theorem ext_sup2 (U V : A.M.Sub κ) : DimensionMeasure.ext κ (U ⊔ V) = DimensionMeasure.ext κ U ⊔ DimensionMeasure.ext κ V := by
  apply DimensionMeasure.e_inj κ
  rw [DimensionMeasure.cellMap, map_sup, DimensionMeasure.cellMap, DimensionMeasure.cellMap]
  exact SubmoduleModel.Sub.pi_sup (fun _ => U) (fun _ => V)

theorem ext_map2 (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    DimensionMeasure.ext κ' (U.map t) = (DimensionMeasure.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply DimensionMeasure.e_inj κ'
  rw [DimensionMeasure.cellMap, DimensionMeasure.e_map, DimensionMeasure.cellMap, stack_map_reg_algebraMap]

theorem ext_comap2 (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    DimensionMeasure.ext κ (B.comap2 t) = (DimensionMeasure.ext κ' B).comap2 (t.map (algebraMap ℚ L)) := by
  apply DimensionMeasure.e_inj κ
  rw [DimensionMeasure.cellMap, DimensionMeasure.baseCompat2, DimensionMeasure.cellMap, stack_comap_reg_algebraMap]

theorem dim_ext (U : A.M.Sub κ) : FiniteRankModel.size2 (DimensionMeasure.ext κ U) = FiniteRankModel.size2 U := by
  have h := DimensionMeasure.eqMap (DimensionMeasure.ext κ U)
  rw [DimensionMeasure.cellMap, FiniteRankModel.dim_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem dist_ext_ext (U V : A.M.Sub κ) : ValuedLattice.dist2 (DimensionMeasure.ext κ U) (DimensionMeasure.ext κ V) = ValuedLattice.dist2 U V := by
  simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim, ← DimensionMeasure.ext_sup2, ← DimensionMeasure.ext_inf3, DimensionMeasure.dim_ext]

theorem generated_e (S : DimensionMeasure.W.M.Sub κ) (hS : DimensionMeasure.W.Generated S) : A.Generated (DimensionMeasure.e κ S) := by
  unfold EquivariantModel.Generated at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [DimensionMeasure.filtrationStep x a hx, DimensionMeasure.cellMap]
    refine SubmoduleModel.Generated.stack fun _ => SubmoduleModel.Generated.gen ?_
    simp only [EquivariantModel.basicSubs, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact SubmoduleModel.Generated.bot _
  | inf _ _ ihx2 hIndRight => rw [map_inf]; exact SubmoduleModel.Generated.inf ihx2 hIndRight
  | sup _ _ ihx2 hIndRight => rw [map_sup]; exact SubmoduleModel.Generated.sup ihx2 hIndRight
  | map t _ ih => rw [DimensionMeasure.e_map]; exact SubmoduleModel.Generated.map _ ih
  | comap t _ ih => rw [DimensionMeasure.baseCompat2]; exact SubmoduleModel.Generated.comap _ ih

theorem generated_ext (U : A.M.Sub κ) (hU : A.Generated U) : DimensionMeasure.W.Generated (DimensionMeasure.ext κ U) := by
  unfold EquivariantModel.Generated at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← DimensionMeasure.filtrationStep x a hx]
    refine SubmoduleModel.Generated.gen ?_
    simp only [EquivariantModel.basicSubs, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [DimensionMeasure.ext_bot]; exact SubmoduleModel.Generated.bot _
  | inf _ _ ihx2 hIndRight => rw [DimensionMeasure.ext_inf3]; exact SubmoduleModel.Generated.inf ihx2 hIndRight
  | sup _ _ ihx2 hIndRight => rw [DimensionMeasure.ext_sup2]; exact SubmoduleModel.Generated.sup ihx2 hIndRight
  | map t _ ih => rw [DimensionMeasure.ext_map2]; exact SubmoduleModel.Generated.map _ ih
  | comap t _ ih => rw [DimensionMeasure.ext_comap2]; exact SubmoduleModel.Generated.comap _ ih

theorem ext_map_int_matrix (t : Matrix κ' κ ℤ) (U : A.M.Sub κ) :
    DimensionMeasure.ext κ' (U.map (t.map (Int.castRingHom ℚ))) = (DimensionMeasure.ext κ U).map (t.map (Int.castRingHom L)) := by
  have h : (t.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = t.map (Int.castRingHom L) := by
    ext i j
    simp
  rw [DimensionMeasure.ext_map2, h]

theorem eq_map_ext_embed_basisColumn [DecidableEq κ] (S : DimensionMeasure.W.M.Sub κ) :
    S = (DimensionMeasure.ext (κ × D) (DimensionMeasure.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply DimensionMeasure.e_inj κ
  rw [DimensionMeasure.e_map, DimensionMeasure.cellMap]
  have hX := DimensionMeasure.hAdmissible34 S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := act2 A.M.W (reg2 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [SubmoduleModel.Sub.mem_pi2]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [arithmeticAction_reg_basisColumn_eq_sum, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show act2 A.M.W (reg2 b (b c₀ • (1 : Matrix κ κ L)))
          (act2 A.M.W (reg2 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← arithmeticAction_mul_apply, ← reg_mul, h1, reg_one, arithmeticAction_one_apply]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [SubmoduleModel.Sub.mem_pi2] at hy
    rw [arithmeticAction_reg_basisColumn_eq_sum]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

theorem exists_generated_dist_lt2 (S : DimensionMeasure.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', DimensionMeasure.W.Generated S' ∧ ValuedLattice.dist2 S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (DimensionMeasure.e κ S) ε hε
  refine ⟨(DimensionMeasure.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    SubmoduleModel.Generated.map _ (DimensionMeasure.generated_ext X hX), ?_⟩
  calc ValuedLattice.dist2 S _
      = ValuedLattice.dist2 ((DimensionMeasure.ext (κ × D) (DimensionMeasure.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((DimensionMeasure.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← DimensionMeasure.eq_map_ext_embed_basisColumn S]
    _ ≤ ValuedLattice.dist2 (DimensionMeasure.ext (κ × D) (DimensionMeasure.e κ S)) (DimensionMeasure.ext (κ × D) X) := FiniteRankModel.dist_map_le2 _ _ _
    _ = ValuedLattice.dist2 (DimensionMeasure.e κ S) X := DimensionMeasure.dist_ext_ext _ _
    _ < ε := hd

end ScalarExtensionData2

end ZeroEstimates.Field
