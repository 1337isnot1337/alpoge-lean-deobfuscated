/- Reading edition
Constructs contractive maps between subquotient systems induced by matrices compatible
with the defining subspaces, using block diagonal matrices and quotient lifts, and
characterizes images of such maps by membership modulo the target subspace.
-/

module
public import P.Auxiliary.S.SubquotientFiltrationContraction
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Analytic.P.PairedImportBundleE
public import P.Auxiliary.I.InvariantSubspacesAndIdempotents

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels
variable {K : Type} [Field K] {M N P : FiniteRankModel.{0} K}

theorem constPow_unit_eq (A : M.Sub Unit) : (productSub fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (SubmoduleModel.Sub.ext fun x => SubmoduleModel.Sub.mem_comap2.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (arithmeticAction_apply _ _ _).trans (by simp))

theorem arithmetic_action_comp_left {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    act2 W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ act2 W t :=
  LinearMap.ext fun x => funext fun k => by simp [arithmeticAction_apply, map_sum]

def ContractiveSupHom.ofLinearMap2 (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    ContractiveSupHom M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  app_sup A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [SubmoduleModel.Sub.val_sup, SubmoduleModel.Sub.val_sup, Submodule.map_sup]
    rfl
  mapComm t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← arithmetic_action_comp_left, Submodule.map_comp]
    rfl
  distBound2 {ι} _ A B h := by
    rw [← FiniteRankModel.rel_toReal_eq_dim_sub h, ← FiniteRankModel.rel_toReal_eq_dim_sub (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (rel ι A B h)
  app_bot ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [SubmoduleModel.Sub.val_bot2, SubmoduleModel.Sub.val_bot2, Submodule.map_bot]

section SubmoduleSequence
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem quotientLift_le_iff2 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    SubmoduleModel.quotientLift A B S ≤ SubmoduleModel.quotientLift A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v hWitness using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext hWitness
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2

theorem mem_iff_forall {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ SubmoduleModel.quotientLift A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  refine ⟨fun ⟨_, h0⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun ((Submodule.mem_bot K).1 h0) i),
    fun hB => ⟨fun i => SubmoduleModel.Sub.le_iff_pointwise.1 h (hB i), (Submodule.mem_bot K).2 (funext fun i => ?_)⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).2 (hB i)

open Classical in
def blockDiagonalMatrix (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem blockDiagonalMatrix_action_slice {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => act2 M.W (blockDiagonalMatrix ι t) x (i, k)) = act2 M.W t fun k => x (i, k) := by
  funext k
  simp only [arithmeticAction_apply, blockDiagonalMatrix, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

private def subquotientMatrixMap {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA (FiniteRankModel.rel_ne_top _ _)).W →ₗ[K] (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization P Q hQP (FiniteRankModel.rel_ne_top _ _)).W :=
  Submodule.mapQ _ _ ((act2 M.W t).restrict fun _ hx => SubmoduleModel.Sub.le_iff_pointwise.1 hA (SubmoduleModel.Sub.mem_map2.2 ⟨_, hx, rfl⟩))
    fun _ hx => SubmoduleModel.Sub.le_iff_pointwise.1 hB (SubmoduleModel.Sub.mem_map2.2 ⟨_, hx, rfl⟩)

theorem exists_subquotient_contractive_map {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : ContractiveSupHom (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA (FiniteRankModel.rel_ne_top _ _)) (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization P Q hQP (FiniteRankModel.rel_ne_top _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ SubmoduleModel.quotientLift P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ SubmoduleModel.quotientLift A B T.1, ((fun k => x ((), k)) - act2 M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := subquotientMatrixMap hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ SubmoduleModel.quotientLift P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ SubmoduleModel.quotientLift A B S, ∀ i, ((fun k => x (i, k)) - act2 M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v hWitness using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext hWitness
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (SubmoduleModel.Sub.le_iff_pointwise.1 hQP (hxy i)) (SubmoduleModel.Sub.le_iff_pointwise.1 hA (SubmoduleModel.Sub.mem_map2.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA (FiniteRankModel.rel_ne_top _ _)).Sub ι),
      SubmoduleModel.quotientLift P Q (S.1.map (F.compLeft ι)) = ((StrictMeasuredSystem.lift S).map (blockDiagonalMatrix ι t) ⊔ Q.rowProductSubmodule ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - act2 M.W (blockDiagonalMatrix ι t) y) (i, k)) = (fun k => x (i, k)) - act2 M.W t fun k => y (i, k) :=
      fun y i => by rw [← blockDiagonalMatrix_action_slice]; rfl
    rw [key, SubmoduleModel.Sub.val_sup, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, SubmoduleModel.Sub.mem_map2.2 ⟨y, hy, rfl⟩, _, SubmoduleModel.Sub.mem_product_iff.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ SubmoduleModel.Sub.mem_product_iff.1 hq i)⟩
  refine ⟨ContractiveSupHom.ofLinearMap2 F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [StrictMeasuredSystem.rel_eq_rel_lift]
  calc _ = M.rel ((StrictMeasuredSystem.lift S).map (blockDiagonalMatrix ι t) ⊔ Q.rowProductSubmodule ι) ((StrictMeasuredSystem.lift T).map (blockDiagonalMatrix ι t) ⊔ Q.rowProductSubmodule ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.rel_sup_le _ _ _).trans (M.rel_map_le _ _ _)
end SubmoduleSequence

end AuxiliaryTheory.LocalModels
