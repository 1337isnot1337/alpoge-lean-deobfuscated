/- Reading edition
Proves by strong induction on dimension that an element of a simple complex Lie algebra
centralized by the Cartan part of a densely generated semisimple subalgebra is centralized
by the whole subalgebra.
-/

import P.PureShimura.K.KillingRepresentationsAndIdealComplements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.W
open LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {𝔤 𝔲 κ : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔲] [LieAlgebra ℂ 𝔲]

def matrixCentralizer (g : 𝔲 →ₗ⁅ℂ⁆ 𝔤) : LieSubalgebra ℂ 𝔤 where
  carrier := {z | ∀ x, ⁅g x, z⁆ = 0}
  add_mem' u v s := by rw [lie_add, u s, v s, add_zero]
  zero_mem' _ := lie_zero _
  smul_mem' c _ u s := by rw [lie_smul, u s, smul_zero]
  lie_mem' u v s := by rw [leibniz_lie, u s, v s, zero_lie, lie_zero, add_zero]
def IsKillingNondegenerate (𝔠 : LieSubalgebra ℂ 𝔤) : Prop := ∀ x ∈ 𝔠, (∀ y ∈ 𝔠, killingForm ℂ 𝔤 x y = 0) → x = 0
def reindexBasis2 {H : LieSubalgebra ℂ 𝔤} [Fintype κ] (b : LieAlgebra.Basis κ H) {r : ℕ} (e : Fin r ≃ κ) : LieAlgebra.Basis (Fin r) H where
  A := b.A.submatrix e e
  h := b.h ∘ e
  e := b.e ∘ e
  f := b.f ∘ e
  cartan_eq_lieSpan := (e.surjective.range_comp b.h).symm ▸ b.cartan_eq_lieSpan
  span_ef := by rw [e.surjective.range_comp, e.surjective.range_comp, b.span_ef]
  linInd := b.linInd.comp e e.injective
  nondegen := by
    classical exact Matrix.nondegenerate_iff_det_ne_zero.2 ((b.A.det_submatrix_equiv_self e).trans_ne b.nondegen.det_ne_zero)
  sl2 _ := b.sl2 _
  lie_h_h _ _ := b.lie_h_h _ _
  lie_h_e _ _ := b.lie_h_e _ _
  lie_h_f _ _ := b.lie_h_f _ _
  lie_e_f_ne _ _ n := b.lie_e_f_ne _ _ (e.injective.ne n)
theorem isSemisimple_of_cube_eq_self {A : End ℂ 𝔤} (h : A ^ 3 = A) : A.IsSemisimple := End.isSemisimple_of_squarefree_aeval_eq_zero
  ((Polynomial.separable_prod_X_sub_C_iff' (f := id) (s := ({0, 1, -1} : Finset ℂ))).2 fun _ _ _ _ e => e).squarefree (by
    rw [show ∏ i ∈ ({0, 1, -1} : Finset ℂ), (Polynomial.X - Polynomial.C (id i)) = .X ^ 3 - .X by
      rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num), id, id, id, map_neg, map_zero, map_one]; ring,
      map_sub, map_pow, Polynomial.aeval_X, h, sub_self])

variable [FiniteDimensional ℂ 𝔤]
theorem IsKillingNondegenerate.killing_derived_compl_center {𝔠 : LieSubalgebra ℂ 𝔤} (n : IsKillingNondegenerate 𝔠) : IsKilling ℂ (derivedSeries ℂ 𝔠 1) ∧
    IsCompl (derivedSeries ℂ 𝔠 1) (center ℂ 𝔠) :=
  (W.killing_derived_compl_center ℂ 𝔠 inferInstance _ (toMatrixRep (toEnd ℂ 𝔠 𝔤))).2 fun r a => Subtype.ext (n _ r.2 fun y m =>
    (LinearMap.trace_eq_matrix_trace ℂ (finBasis ℂ 𝔤) _).trans ((congrArg Matrix.trace
      (map_mul (LinearMap.toMatrixAlgEquiv (finBasis ℂ 𝔤)) _ _)).trans (a ⟨y, m⟩)))
theorem small {H : LieSubalgebra ℂ 𝔤} [Fintype κ] (b : LieAlgebra.Basis κ H) (l : Fintype.card κ ≤ 1) :
    finrank ℂ 𝔤 ≤ 3 * Fintype.card κ := by
  have := Fintype.card_le_one_iff_subsingleton.1 l
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty κ
  · exact (finrank_zero_iff_forall_zero.2 fun x => by
      simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top x)).trans_le (Nat.zero_le _)
  refine (finrank_le_of_span_eq_top (v := ![b.e i, b.f i, ⁅b.e i, b.f i⁆]) (eq_top_iff.2 fun x _ => ?_)).trans
    (by simpa using Nat.succ_le_of_lt (Fintype.card_pos_iff.2 ⟨i⟩))
  obtain ⟨p, q, r, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.1 ((LieSubalgebra.lieSpan_le (K := (b.sl2 i).toLieSubalgebra ℂ)).2
    (Set.union_subset (Set.range_subset_iff.2 fun j => IsSl2Triple.mem_toLieSubalgebra_iff.2
      ⟨1, 0, 0, by simp [Subsingleton.elim j i]⟩) (Set.range_subset_iff.2 fun j => IsSl2Triple.mem_toLieSubalgebra_iff.2
        ⟨0, 1, 0, by simp [Subsingleton.elim j i]⟩)) (b.span_ef.ge (LieSubalgebra.mem_top x)))
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨![p, q, r], by simp [Fin.sum_univ_three]⟩

variable [IsKilling ℂ 𝔤]
theorem eq_zero_of_cartan_nilpotent {H : LieSubalgebra ℂ 𝔤} [H.IsCartanSubalgebra] {z : 𝔤} (m : z ∈ H) (n : IsNilpotent (LieAlgebra.ad ℂ 𝔤 z)) :
    z = 0 := eq_zero_of_central (LinearMap.congr_fun (End.eq_zero_of_isNilpotent_isSemisimple n
  (IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra m)))
theorem engel_killing_nondegenerate (z : 𝔤) : IsKillingNondegenerate (LieSubalgebra.engel ℂ z) := fun x m a => by
  have k : ∀ j x y, killingForm ℂ 𝔤 x ((LieAlgebra.ad ℂ 𝔤 z ^ j) y) =
      (-1) ^ j * killingForm ℂ 𝔤 ((LieAlgebra.ad ℂ 𝔤 z ^ j) x) y := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro x y
      rw [pow_succ, End.mul_apply, ih, ← pow_succ, pow_succ' (LieAlgebra.ad ℂ 𝔤 z), End.mul_apply, ad_apply, ad_apply,
        traceForm_apply_lie_apply']
      ring
  obtain ⟨j, e⟩ := (LieSubalgebra.mem_engel_iff ℂ z x).1 m
  obtain ⟨l, c, p⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow (LieAlgebra.ad ℂ 𝔤 z)).and
    (Filter.eventually_ge_atTop j)).exists
  refine (IsKilling.killingForm_nondegenerate ℂ 𝔤).1 x fun y => ?_
  obtain ⟨u, q, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := y)))
  simp [a u ((LieSubalgebra.mem_engel_iff ℂ z u).2 ⟨l, q⟩), k, End.pow_map_zero_of_le p e]
omit [IsKilling ℂ 𝔤] in
theorem exists_abelian_of_four_le_finrank {C : LieSubalgebra ℂ 𝔤} (n : IsKillingNondegenerate C) (l : 4 ≤ finrank ℂ C) : ∃ T ≤ C, IsLieAbelian T ∧ 1 < finrank ℂ T ∧
    ∀ z ∈ T, IsNilpotent (LieAlgebra.ad ℂ 𝔤 z) → z = 0 := by
  obtain ⟨_, c⟩ := n.killing_derived_compl_center
  obtain ⟨y, _⟩ := exists_isCartanSubalgebra_engel ℂ (derivedSeries ℂ C 1)
  obtain ⟨κ, _, ⟨b⟩⟩ := right_independent_of_basis_change (LieSubalgebra.engel ℂ y)
  let j := C.toSubmodule.subtype ∘ₗ ((derivedSeries ℂ C 1).toSubmodule.subtype ∘ₗ
    (LieSubalgebra.engel ℂ y).toSubmodule.subtype).coprod (center ℂ C).toSubmodule.subtype
  have r : ∀ v (x : C), ⁅j v, x.1⁆ = ⁅v.1.1.1.1, x.1⁆ := fun v x => congrArg Subtype.val
    (show ⁅v.1.1.1 + v.2.1, x⁆ = ⁅v.1.1.1, x⁆ by rw [add_lie, ← lie_skew v.2.1, v.2.2, neg_zero, add_zero])
  have a : ∀ v w, ⁅j v, j w⁆ = 0 := fun v w => (r v _).trans ((lie_skew _ _).symm.trans (neg_eq_zero.2 ((r w _).trans
    (congrArg (·.1.1.1) (b.isLieAbelian_cartan.trivial w.1 v.1)))))
  have z : ∀ v, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (j v)) → v = 0 := fun ⟨t, s⟩ p => by
    obtain rfl : t = 0 := Subtype.ext (eq_zero_of_cartan_nilpotent t.2 (p.imp fun k e => LinearMap.ext fun x => Subtype.ext (Subtype.ext
      ((map_pow_apply_of_intertwine (C.incl.comp (derivedSeries ℂ C 1).incl).toLinearMap (fun x => (r (t, s) x.1).symm) k x).trans
        (LinearMap.congr_fun e _)))))
    rw [show j (0, s) = s.1.1 from zero_add _] at p
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (n _ s.1.2 fun y m => (LinearMap.isNilpotent_trace_of_isNilpotent
      (Commute.isNilpotent_mul_right (sub_eq_zero.1 (((LieAlgebra.ad ℂ 𝔤).map_lie y _).symm.trans
        ((congrArg _ (congrArg Subtype.val (s.2 ⟨y, m⟩))).trans (map_zero _)))).symm p)).eq_zero)))
  refine ⟨⟨LinearMap.range j, fun ⟨v, p⟩ ⟨w, q⟩ => p ▸ q ▸ ⟨0, (map_zero j).trans (a v w).symm⟩⟩, fun _ ⟨v, p⟩ => p ▸ Subtype.property _,
    ⟨by rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩; exact Subtype.ext (a v w)⟩, lt_of_lt_of_eq ?_ (LinearMap.finrank_range_of_inj
      ((injective_iff_map_eq_zero j).2 fun v e => z v (by simp [e]))).symm, fun _ ⟨v, p⟩ q => p ▸ z v (p ▸ q) ▸ map_zero j⟩
  have := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.2 c)
  have s : _ → finrank ℂ (derivedSeries ℂ C 1).toSubmodule ≤ _ := small b
  rw [finrank_prod, show (LieSubalgebra.engel ℂ y).toSubmodule = _ from b.coe_cartan_eq_span, finrank_span_eq_card b.linInd]
  omega

variable [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲]
theorem centralizer_killing_nondegenerate2 (g : 𝔲 →ₗ⁅ℂ⁆ 𝔤) : IsKillingNondegenerate (matrixCentralizer g) := fun x m a => (IsKilling.killingForm_nondegenerate ℂ 𝔤).1 x fun y => by
  obtain ⟨z, p, q⟩ := hLiftApprox ((LieAlgebra.ad ℂ 𝔤).comp g) (Q := LinearMap.ker (killingForm ℂ 𝔤 x)) le_top
    (fun s w _ => neg_eq_zero.1 ((traceForm_apply_lie_apply' ℂ 𝔤 𝔤 (g s) x w).symm.trans (by simp [m s]))) (m := y) trivial
  simpa [a z p] using q
theorem exists_cartan_containing_image {H' : LieSubalgebra ℂ 𝔲} [H'.IsCartanSubalgebra] (g : 𝔲 →ₗ⁅ℂ⁆ 𝔤) :
    ∃ H : LieSubalgebra ℂ 𝔤, H.IsCartanSubalgebra ∧ ∀ x ∈ H', g x ∈ H := by
  obtain ⟨κ, _, ⟨b⟩⟩ := right_independent_of_basis_change H'
  obtain ⟨y, c⟩ := exists_isCartanSubalgebra_engel ℂ (matrixCentralizer (g.comp H'.incl))
  generalize LieSubalgebra.engel ℂ y = T at c
  have k : ∀ x ∈ matrixCentralizer (g.comp H'.incl), x ∈ (T.map (matrixCentralizer _).incl).normalizer → x ∈ T.map (matrixCentralizer _).incl := fun x m a =>
    ⟨⟨x, m⟩, c.2.le ((T.mem_normalizer_iff _).2 fun z p => ((LieSubalgebra.mem_normalizer_iff _ x).1 a _ ⟨z, p, rfl⟩).elim
      fun w q => (Subtype.ext q.2 : w = ⁅(⟨x, m⟩ : matrixCentralizer _), z⁆) ▸ q.1), rfl⟩
  have l : ∀ x ∈ H', g x ∈ T.map (matrixCentralizer _).incl := fun x m => k _ (fun z => (g.map_lie _ x).symm.trans ((congrArg g (congrArg
    Subtype.val (b.isLieAbelian_cartan.trivial z ⟨x, m⟩))).trans (map_zero g))) ((LieSubalgebra.mem_normalizer_iff _ _).2
      fun _ ⟨z, _, e⟩ => e ▸ (congrArg (· ∈ T.map (matrixCentralizer _).incl) (z.2 ⟨x, m⟩)).mpr (zero_mem _))
  refine ⟨_, ⟨(T.equivMapOfInjective _ Subtype.val_injective).surjective.lieAlgebra_isNilpotent, le_antisymm (fun x a =>
    k x (fun z => (Submodule.span_le (p := LinearMap.ker ((LieAlgebra.ad ℂ 𝔤).toLinearMap.flip x ∘ₗ g.toLinearMap))).2
      (Set.range_subset_iff.2 fun i => ?_) (b.coe_cartan_eq_span.le z.2)) a) (LieSubalgebra.le_normalizer _)⟩, l⟩
  obtain ⟨w, -, e⟩ := (LieSubalgebra.mem_normalizer_iff' _ x).1 a _ (l _ (b.h' i).2)
  obtain ⟨v, p, q⟩ := left_common_of_level_four_rigidity (fun _ : Unit => LieAlgebra.ad ℂ 𝔤 (g (b.h i))) (fun _ _ => rfl)
    (fun _ => exists_bounded_integer_eigen_poly b ((LieAlgebra.ad ℂ 𝔤).comp g) i) (G := fun v => ⁅g (b.h i), v⁆ = w.1) (fun _ q v p => by
      rw [lie_sub, lie_smul, ad_apply, p, show ⁅g (b.h i), w.1⁆ = 0 from w.2 (b.h' i), smul_zero, sub_zero]) e.symm
  exact e.symm.trans (p.symm.trans (q ()))
theorem cartan_embedding {H' : LieSubalgebra ℂ 𝔲} [c : H'.IsCartanSubalgebra] {g : 𝔲 →ₗ⁅ℂ⁆ 𝔤} (i : Function.Injective g)
    {H 𝔯 : LieSubalgebra ℂ 𝔤} [H.IsCartanSubalgebra] (h : ∀ x ∈ H', g x ∈ H) (r : ∀ y, y ∈ 𝔯 ↔ ∃ x, g x = y) : Lie.IntegralChangeOfBasis H 𝔯 := by
  obtain ⟨κ, _, ⟨b⟩⟩ := right_independent_of_basis_change H'
  let _ := LieRingModule.compLieHom 𝔤 g
  have := LieModule.compLieHom 𝔤 g
  have m := fun x => (r _).2 ⟨x, rfl⟩
  have k : ∀ x, (∀ y ∈ H', ⁅g x, g y⁆ = 0) → x ∈ H' := fun x a => c.2.le ((H'.mem_normalizer_iff x).2 fun y p =>
    (i ((g.map_lie x y).trans ((a y p).trans (map_zero g).symm))).symm ▸ zero_mem _)
  refine ⟨fun y p a => ?_, fun y p a => ?_, fun y ⟨p, a⟩ => ?_⟩ <;> obtain ⟨x, rfl⟩ := (r y).1 p
  · exact eq_zero_of_central (lie_eq_zero_of_traceForm_zero (M := 𝔤) (x := x) fun y => a _ (m y))
  · exact h x (k x fun y q => a _ ⟨m y, h y q⟩)
  refine (Submodule.mem_comap (f := g.toLinearMap)).1 (Submodule.span_le.2 ?_ (b.coe_cartan_eq_span.le (k x fun y q =>
    congrArg Subtype.val (trivial_lie_zero H H ⟨_, a⟩ ⟨_, h y q⟩))))
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨⟨m _, h _ (b.h' j).2⟩, top_le_iff.1 (binaryValuation b ((LieAlgebra.ad ℂ 𝔤).comp g) fun w v q =>
    Submodule.mem_iSup_of_mem (w j) (End.mem_eigenspace_iff.2 (q j)))⟩

variable (𝔤) in
def IsTrivialOn : Prop := ∀ (𝔲 : Type) [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲] (f : 𝔲 →ₗ⁅ℂ⁆ 𝔤) 𝔥 𝓜,
  GeneratingSetData 𝔥 𝓜 → (∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) → ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) →
    ∀ x, ⁅f x, a⁆ = 0
variable (ih : ∀ (𝔩 : Type) [LieRing 𝔩] [LieAlgebra ℂ 𝔩] [FiniteDimensional ℂ 𝔩] [IsKilling ℂ 𝔩], finrank ℂ 𝔩 < finrank ℂ 𝔤 →
  IsTrivialOn 𝔩)
include ih
section
variable {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜 : Set 𝔲} {f : 𝔲 →ₗ⁅ℂ⁆ 𝔤} (d : GeneratingSetData 𝔥 𝓜)
  (c : ∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) {a : 𝔤} (h : ∀ x ∈ 𝔥, ⁅f x, a⁆ = 0)
include d c h
omit [IsKilling ℂ 𝔤] in
theorem sub2 {𝔠 : LieSubalgebra ℂ 𝔤} (t : 𝔠 ≠ ⊤) (n : IsKillingNondegenerate 𝔠) (f' : 𝔲 →ₗ⁅ℂ⁆ 𝔤) (m : ∀ x, f' x ∈ 𝔠)
    (e : ∀ x, ∀ y ∈ 𝔠, ⁅f x, y⁆ = ⁅f' x, y⁆) (p : a ∈ 𝔠) (x : 𝔲) : ⁅f x, a⁆ = 0 := by
  obtain ⟨_, k⟩ := n.killing_derived_compl_center
  let f₁ : 𝔲 →ₗ⁅ℂ⁆ 𝔠 := ⟨f'.toLinearMap.codRestrict 𝔠.toSubmodule m, Subtype.ext (f'.map_lie _ _)⟩
  let g : 𝔲 →ₗ⁅ℂ⁆ derivedSeries ℂ 𝔠 1 := ⟨f₁.toLinearMap.codRestrict (derivedSeries ℂ 𝔠 1).toSubmodule fun x =>
    LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map (bracket_span_eq_top.ge trivial)), Subtype.ext (f₁.map_lie _ _)⟩
  obtain ⟨u, q, v, r, s⟩ := (LieSubmodule.mem_sup _ _ ⟨a, p⟩).1 (k.sup_eq_top.ge trivial)
  have l : ∀ x (y : derivedSeries ℂ 𝔠 1), ⁅g x, y⁆.1.1 = ⁅f x, y.1.1⁆ := fun x y => (e x _ y.1.2).symm
  have o : ∀ x, ⁅g x, (⟨u, q⟩ : derivedSeries ℂ 𝔠 1)⁆.1.1 = ⁅f x, a⁆ := fun x => ((e x a p).trans (congrArg Subtype.val
    (show ⁅f₁ x, (⟨a, p⟩ : 𝔠)⁆ = ⁅f₁ x, u⁆ by rw [← s, lie_add, r, add_zero]))).symm
  refine (o x).symm.trans (congrArg (·.1.1) (ih _ ((Submodule.finrank_le (derivedSeries ℂ 𝔠 1).toSubmodule).trans_lt
    (Submodule.finrank_lt (s := 𝔠.toSubmodule) fun z => t (eq_top_iff.2 z.ge))) 𝔲 g 𝔥 𝓜 d (fun μ b => LinearMap.ext fun y =>
      Subtype.ext (Subtype.ext ?_)) _ (fun x b => Subtype.ext (Subtype.ext ((o x).trans (h x b)))) x))
  simpa only [pow_three, End.mul_apply, ad_apply, l] using LinearMap.congr_fun (c μ b) y.1.1
theorem derive_indexed_scheme_bound {z : 𝔤} (n : ¬IsNilpotent (LieAlgebra.ad ℂ 𝔤 z)) (m : z ∈ matrixCentralizer f) (p : ∃ k, (LieAlgebra.ad ℂ 𝔤 z ^ k) a = 0) (x : 𝔲) :
    ⁅f x, a⁆ = 0 :=
  sub2 ih d c h (fun t => n (End.isNilpotent_iff_of_finite.2 fun y => (LieSubalgebra.mem_engel_iff ℂ z y).1 (t.ge trivial)))
    (engel_killing_nondegenerate z) f (fun x => (LieSubalgebra.mem_engel_iff ℂ z _).2 ⟨1, by rw [pow_one, ad_apply, ← lie_skew, m, neg_zero]⟩)
    (fun _ _ _ => rfl) ((LieSubalgebra.mem_engel_iff ℂ z a).2 p) x
theorem mem_of_four_le_finrank (l : 4 ≤ finrank ℂ (matrixCentralizer f)) : a ∈ matrixCentralizer f := by
  obtain ⟨T, t, _, r, z⟩ := exists_abelian_of_four_le_finrank (centralizer_killing_nondegenerate2 f) l
  let C : LieSubmodule ℂ T 𝔤 := ⟨(matrixCentralizer (f.comp 𝔥.incl)).toSubmodule, fun {y v} => (matrixCentralizer _).lie_mem fun x => t y.2 x.1⟩
  have e := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ T C)
  rw [LieSubmodule.iSup_toSubmodule] at e
  refine (iSup_le (a := (matrixCentralizer f).toSubmodule.comap C.toSubmodule.subtype) fun χ v p => ?_) (e.ge (x := ⟨a, fun x => h x x.2⟩) trivial)
  obtain ⟨y, q, n⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Weight.toLinear ℂ T C χ)
    (by rwa [finrank_self]))
  refine derive_indexed_scheme_bound ih d c (fun x b => v.2 ⟨x, b⟩) (fun s => n (Subtype.ext (z _ y.2 s))) (t y.2)
    (((mem_genWeightSpace C χ v).1 p y).imp fun k s => ?_)
  rw [show χ y = 0 from q, zero_smul, sub_zero] at s
  exact (map_pow_apply_of_intertwine C.incl.toLinearMap (g := toEnd ℂ T C y) (fun _ => rfl) k v).symm.trans (congrArg Subtype.val s)
end

omit [IsKilling ℂ 𝔤] in
theorem lie_eq_zero_of_centralizes_of_generatingSetData [IsSimple ℂ 𝔤] (powAct : CartanConjugacy) (toPoint2 : CentralizerRankDichotomy) {𝔲 : LieSubalgebra ℂ 𝔤} [IsKilling ℂ 𝔲] {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜}
    (d : GeneratingSetData 𝔥 𝓜) (c : ∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 μ.1 ^ 3 = LieAlgebra.ad ℂ 𝔤 μ.1) {a : 𝔤} (h : ∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) (x : 𝔲) :
    ⁅x.1, a⁆ = 0 := by
  have := (faithful_representation_statement 𝔲 𝔥 𝓜 d).1
  obtain ⟨y, _⟩ := exists_isCartanSubalgebra_engel ℂ 𝔥
  choose! α a1 a2 using fun μ (m : μ ∈ 𝓜) => inner_frame_apply_eq_matrix_sum powAct (LieSubalgebra.engel ℂ y) ⟨μ, d.mem m⟩
    (isSemisimple_of_cube_eq_self (LinearMap.ext fun z => Subtype.ext (Subtype.ext (LinearMap.congr_fun (c μ m) z.1.1))))
  replace d := GeneratingSetData.inner_frame_apply_eq_matrix_sum d fun μ m => ⟨a1 μ m, (a2 μ m).elim fun ν p => p.2 ▸ ν.2⟩
  replace c : ∀ ν ∈ (fun μ => α μ μ) '' 𝓜, LieAlgebra.ad ℂ 𝔤 (𝔲.incl ν) ^ 3 = LieAlgebra.ad ℂ 𝔤 (𝔲.incl ν) :=
    Set.forall_mem_image.2 fun μ m => (a1 μ m _ (toMatrixRep ((LieAlgebra.ad ℂ 𝔤).comp 𝔲.incl))).elim fun g p =>
      (LinearMap.toMatrixAlgEquiv (finBasis ℂ 𝔤)).injective ((map_pow _ _ 3).trans ((congrArg (· ^ 3) (p μ)).trans
        ((g.conj_pow _ 3).trans ((congrArg (_ * · * _) ((map_pow (LinearMap.toMatrixAlgEquiv (finBasis ℂ 𝔤)) _ 3).symm.trans
          (congrArg _ (c μ m)))).trans (p μ).symm))))
  obtain ⟨T, _, t⟩ := exists_cartan_containing_image (H' := LieSubalgebra.engel ℂ y) 𝔥.incl
  obtain ⟨H, _, t'⟩ := exists_cartan_containing_image (H' := T) 𝔲.incl
  obtain ⟨κ, _, ⟨b⟩⟩ := right_independent_of_basis_change H
  by_cases n : ∀ I : LieIdeal ℂ 𝔲, (∀ x ∈ I, x ∈ 𝔥) → I = ⊥
  · exact (toPoint2 𝔤 H _ (reindexBasis2 b (Fintype.equivFin κ).symm) 𝔲 𝔥 _ ‹_› d (cartan_embedding Subtype.val_injective t' fun y =>
      ⟨fun m => ⟨⟨y, m⟩, rfl⟩, fun ⟨z, e⟩ => e ▸ z.2⟩) (cartan_embedding (g := 𝔲.incl.comp 𝔥.incl) (Subtype.val_injective.comp
        Subtype.val_injective) (fun x m => t' _ (t x m)) fun y => ⟨fun ⟨z, m, e⟩ => ⟨⟨z, m⟩, e⟩, fun ⟨z, e⟩ => ⟨z.1, z.2, e⟩⟩)
      (fun ν m => ⟨m.elim fun μ p => (a2 μ p.1).elim fun s q => t' _ (p.2 ▸ (congrArg (· ∈ T) q.2).mpr (t s q.1)), c ν m⟩) n
      fun z m z0 p a q r x s => derive_indexed_scheme_bound ih d c r (fun k => z0 (eq_zero_of_cartan_nilpotent m k)) (fun x => p _ x.2) ⟨1, q⟩ ⟨x, s⟩).elim
      (fun l => mem_of_four_le_finrank ih d c h l x) fun k => k a h _ x.2
  simp only [not_forall] at n
  obtain ⟨I, m, n⟩ := n
  obtain ⟨p, q⟩ := consequence_of_common_and_shared I
  have := isKilling_ideal I
  exact sub2 ih d c h (𝔠 := matrixCentralizer (𝔲.incl.comp I.incl))
    (fun t => n (eq_bot_iff.2 fun x k => Subtype.ext (eq_zero_of_central fun y => t.ge (LieSubalgebra.mem_top y) ⟨x, k⟩)))
    (centralizer_killing_nondegenerate2 (𝔲.incl.comp I.incl)) (𝔲.incl.comp p) (fun x i => congrArg Subtype.val ((q x).2.2.2 _ i.2))
    (fun x y k => sub_eq_zero.1 ((sub_lie _ _ y).symm.trans (k ⟨_, (q x).1⟩))) (fun i => h _ (m _ i.2)) x

omit ih in
theorem centralizer_of_dense_specialization : CentralizerVanishingReduction := fun powAct toPoint2 𝔤 𝔲 _ _ _ _ => by
  suffices IsTrivialOn 𝔤 from @this 𝔲
  induction hn : finrank ℂ 𝔤 using Nat.strong_induction_on generalizing 𝔤 with | _ n ih =>
  subst hn
  replace ih := fun (𝔩 : Type) [LieRing 𝔩] [LieAlgebra ℂ 𝔩] [FiniteDimensional ℂ 𝔩] [IsKilling ℂ 𝔩] p =>
    @ih _ p 𝔩 ‹_› ‹_› ‹_› ‹_› rfl
  intro 𝔲 _ _ _ _ f 𝔥 𝓜 d c a h x
  by_cases s : IsSimple ℂ 𝔤
  · have := isKilling_ideal f.rangeRestrict.kerᶜ
    have := (LieEquiv.ofBijective _ (bijective_restrict_kerCompl _ f.surjective_rangeRestrict)).isKilling
    exact lie_eq_zero_of_centralizes_of_generatingSetData ih powAct toPoint2 ((faithful_representation_statement 𝔲 𝔥 𝓜 d).2.2 _ _ f.surjective_rangeRestrict) (Set.forall_mem_image.2 c)
      (fun _ ⟨y, m, e⟩ => e ▸ h y m) (f.rangeRestrict x)
  have k : ∀ I : LieIdeal ℂ 𝔤, I ≠ ⊥ → ∀ a : 𝔤, (∀ y ∈ I, ⁅y, a⁆ = 0) → (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → ⁅f x, a⁆ = 0 :=
      fun I n a m h => by
    obtain ⟨p, q⟩ := consequence_of_common_and_shared I
    have := isKilling_ideal I
    exact sub2 ih d c h (𝔠 := matrixCentralizer I.incl) (fun t => n (eq_bot_iff.2 fun x k => eq_zero_of_central fun y => t.ge (LieSubalgebra.mem_top y) ⟨x, k⟩))
      (centralizer_killing_nondegenerate2 I.incl) (p.comp f) (fun x i => (q _).2.2.2 _ i.2)
      (fun x y k => sub_eq_zero.1 ((sub_lie _ _ y).symm.trans (k ⟨_, (q _).1⟩))) (fun i => m _ i.2) x
  refine by_contra fun z => s ⟨fun I => by_contra fun n => z ?_, fun b => z (b.trivial _ _)⟩
  obtain ⟨p, q⟩ := consequence_of_common_and_shared I
  have r : ∀ x ∈ 𝔥, ⁅f x, p a⁆ = 0 := fun x m => by
    rw [← sub_add_cancel (f x) (p (f x)), add_lie, (q a).2.2.2 _ (q _).1, ← p.map_lie, h x m, map_zero, add_zero]
  rw [← sub_add_cancel a (p a), lie_add, k I (not_or.1 n).1 _ (q a).2.2.2 r, k Iᶜ (mt compl_eq_bot.1 (not_or.1 n).2) _
    (fun y m => (inf_compl_eq_bot (a := I)).le ⟨I.lie_mem (q a).1, lie_mem_left ℂ 𝔤 _ _ _ m⟩) fun x m => by
      rw [lie_sub, h x m, r x m, sub_zero], add_zero]

end PureShimura2.BinaryPolynomial2.W
