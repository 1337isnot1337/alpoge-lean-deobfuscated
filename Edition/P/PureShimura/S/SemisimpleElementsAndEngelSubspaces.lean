/- Reading edition
Characterizes eigenvectors and polynomial annihilation for diagonalized matrices, bounds
dimensions of scalar extensions, and constructs semisimple elements with integral
eigenvalues inside Engel and centralizing subspaces of the Lie algebra.
-/

import P.PureShimura.C.CharpolyTrailingDegreeAndEigenvalueBounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix Polynomial Module LieAlgebra LieModule LieSubalgebra

variable {ι R k K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field K] {c : ι → Matrix ι ι ℤ}
variable {P P' A B g δ : Matrix ι ι k} {d : ι → k} {v : ι → k}
theorem mulVec_eq_sum_cols (P : Matrix ι ι R) (u : ι → R) : P *ᵥ u = ∑ j, u j • Pᵀ j := by ext; simp [mulVec, dotProduct, mul_comm]
theorem co (e : P * P' = 1) (h : A * P = P * diagonal d) {μ} (z : A *ᵥ v = μ • v) {i} (n : (P' *ᵥ v) i ≠ 0) : d i = μ := by
  have := congrFun (congrArg (P' *ᵥ ·) z) i
  simp only [mulVec_mulVec] at this
  rw [← mul_one A, ← e, ← mul_assoc, ← mul_assoc, exists_integral_conjugate e h, ← mulVec_mulVec, mulVec_diagonal, mulVec_smul] at this
  exact mul_right_cancel₀ n this
theorem coeffLift (e : P * P' = 1) (h : A * P = P * diagonal d) {μ} (z : ∀ i, (P' *ᵥ v) i ≠ 0 → d i = μ) : A *ᵥ v = μ • v := by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_smul]
  refine congrArg _ (funext fun i => (mulVec_diagonal _ _ i).trans ?_)
  by_cases n : (P' *ᵥ v) i = 0
  · simp [n]
  · rw [z i n]; rfl
theorem ext_of_mulVec_columns (e : P * P' = 1) (h : ∀ i, A *ᵥ Pᵀ i = B *ᵥ Pᵀ i) : A = B :=
  (IsUnit.of_mul_eq_one P' e).mul_right_cancel (Matrix.ext fun a i => congrFun (h i) a)
theorem aeval_eq_zero_iff_eval_diagonal (e : P * P' = 1) (h : A * P = P * diagonal d) {p : k[X]} : aeval A p = 0 ↔ ∀ i, p.eval (d i) = 0 :=
  ⟨fun z i => (hPrimeCase e (aeval_mul_eq_mul_diagonal_eval h p)).1 (by rw [z, zero_mulVec]), fun z => ext_of_mulVec_columns e fun i => by rw [(hPrimeCase e (aeval_mul_eq_mul_diagonal_eval h p)).2 (z i), zero_mulVec]⟩
theorem isSemisimple_of_separable {p : k[X]} (s : p.Separable) (z : aeval A p = 0) : IsSemisimpleMatrix A :=
  End.isSemisimple_of_squarefree_aeval_eq_zero s.squarefree ((aeval_algHom_apply toLinAlgEquiv' _ _).trans (by rw [z, map_zero]))
theorem semisimple_of_diagonalizable (e : P * P' = 1) (h : A * P = P * diagonal d) : IsSemisimpleMatrix A := by
  classical
  exact isSemisimple_of_separable (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id : (∏ μ ∈ Finset.univ.image d, (X - C μ)).Separable)
    ((aeval_eq_zero_iff_eval_diagonal e h).2 fun i => by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp))
theorem IsSemisimpleMatrix.nsmul_eq_zero_of_mem_kernel (s : IsSemisimpleMatrix A) {N : ℕ} (z : A ^ N *ᵥ v = 0) : A *ᵥ v = 0 := by
  simpa using End.mem_eigenspace_iff.1 ((s.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((End.mem_maxGenEigenspace _ 0 v).2 ⟨N, by rwa [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply]⟩))
theorem finrank_extension_le [Algebra K k] (U : Submodule K (ι → K)) : finrank k (ex k U) ≤ finrank K U := by
  let β := finBasis K U
  have l : ex k U ≤ .span k (Set.range fun j => algebraMap K k ∘ (β j).1) := extend_le fun x m => by
    rw [show algebraMap K k ∘ x = ∑ j, β.repr ⟨x, m⟩ j • algebraMap K k ∘ (β j).1 by
      ext i
      refine (congrArg (algebraMap K k) (congrFun (congrArg Subtype.val (β.sum_repr ⟨x, m⟩)) i).symm).trans ?_
      simp [Algebra.smul_def, -Basis.sum_repr]]
    exact sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact (Submodule.finrank_mono l).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
section
variable {U : Submodule k (ι → k)} {Ω : Set (Matrix ι ι k)}
def orbitSpan (Ω : Set (Matrix ι ι k)) (S : Set (ι → k)) : Submodule k (ι → k) := .span k {v | ∃ ω ∈ Ω, ∃ x ∈ S, v = ω *ᵥ x}
theorem orbitSpan_le {S} {W : Submodule k (ι → k)} (h : ∀ ω ∈ Ω, ∀ x ∈ S, ω *ᵥ x ∈ W) : orbitSpan Ω S ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨ω, a, x, b, rfl⟩; exact h ω a x b)
theorem commute_aeval (h : B * A = A * B) (p : k[X]) : B * aeval A p = aeval A p * B := by
  rw [aeval_eq_sum_range]; exact Commute.sum_right _ _ _ fun i _ => (Commute.pow_right h i).smul_right _
variable (sp : ⊤ ≤ orbitSpan Ω U) (cm : ∀ ω ∈ Ω, ω * A = A * ω) (st : ∀ x ∈ U, A *ᵥ x ∈ U)
include st
theorem aeval_mulVec_restrict (p : k[X]) (x : U) : aeval A p *ᵥ x.1 = (aeval (A.mulVecLin.restrict st) p x).1 := by
  have : ∀ m : ℕ, A ^ m *ᵥ x.1 = ((A.mulVecLin.restrict st ^ m) x).1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ih]; rfl
  simp [aeval_eq_sum_range, sum_mulVec, smul_mulVec, this]
include sp cm
theorem exists_monic_annihilating : ∃ f : k[X], f.Monic ∧ f.natDegree = finrank k U ∧ aeval A f = 0 :=
  ⟨_, (A.mulVecLin.restrict st).charpoly_monic, LinearMap.charpoly_natDegree _, ext_iff_mulVec.2 fun v => (orbitSpan_le
    (W := LinearMap.ker (mulVecLin _)) (fun ω a x b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← commute_aeval (cm ω a), ← mulVec_mulVec, aeval_mulVec_restrict st _ ⟨x, b⟩,
        LinearMap.aeval_self_charpoly]
      exact mulVec_zero _) (sp trivial)).trans (zero_mulVec v).symm⟩
theorem mem_nilpotentPart {N : ℕ} (z : A ^ N *ᵥ v = 0) : v ∈ orbitSpan Ω {x | x ∈ U ∧ ∃ M : ℕ, A ^ M *ᵥ x = 0} := by
  obtain ⟨q, hCharpolyFactor, hXNotDvdQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ A.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 A.charpoly = M at hCharpolyFactor
  rw [C_0, sub_zero] at hCharpolyFactor hXNotDvdQ
  obtain ⟨a, b, e⟩ := (irreducible_X.coprime_iff_not_dvd.2 hXNotDvdQ).pow_left (m := N)
  have : aeval A (b * q) *ᵥ v = v := by
    have := congrArg (aeval A · *ᵥ v) e
    simpa [add_mulVec, ← mulVec_mulVec, z] using this
  rw [← this]
  refine orbitSpan_le (W := Submodule.comap (mulVecLin _) (orbitSpan Ω {x | x ∈ U ∧ ∃ M : ℕ, A ^ M *ᵥ x = 0})) (fun ω s x t => Submodule.subset_span ⟨ω, s, aeval A (b * q) *ᵥ x,
    ⟨aeval_mulVec_restrict st _ ⟨x, t⟩ ▸ Subtype.prop _, M, ?_⟩, ?_⟩) (sp trivial)
  · rw [mulVec_mulVec, ← aeval_X_pow (R := k), ← map_mul, mul_left_comm, ← hCharpolyFactor, map_mul, aeval_self_charpoly, mul_zero, zero_mulVec]
  · rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, commute_aeval (cm ω s)]
end

variable (h : IsLieStructure c) [CharZero k] [CharZero K]
include h
theorem IsLieStructure.structureMatrix_mulVec_of_commute (r : ∀ x, B * structureMatrix3 c k x = structureMatrix3 c k x * B) (x) : structureMatrix3 c k (B *ᵥ x) = B * structureMatrix3 c k x := ext_iff_mulVec.2 fun y => by
  rw [h.alt, mulVec_mulVec, ← r, ← mulVec_mulVec, ← mulVec_mulVec, h.alt k x, mulVec_neg]
theorem IsLieStructure.base_scale_input (x y z : ι → R) : structureMatrix3 c R x *ᵥ structureMatrix3 c R y *ᵥ z = structureMatrix3 c R (structureMatrix3 c R x *ᵥ y) *ᵥ z + structureMatrix3 c R y *ᵥ structureMatrix3 c R x *ᵥ z := by
  rw [h.monoElt, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
theorem IsLieStructure.lieCenter (S : k → Set (ι → k)) (sp : Submodule.span k (⋃ μ, S μ) = ⊤)
    (cm : ∀ μ ν, μ ≠ ν → ∀ u ∈ S μ, ∀ v ∈ S ν, structureMatrix3 c k u *ᵥ v = 0) : ∃ (ω P P' : Matrix ι ι k) (d : ι → k), P * P' = 1 ∧
      (∀ i, Pᵀ i ∈ S (d i)) ∧ (∀ μ, ∀ v ∈ S μ, ω *ᵥ v = μ • v) ∧ ∀ x, ω * structureMatrix3 c k x = structureMatrix3 c k x * ω := by
  obtain ⟨P, P', e, m⟩ := right_independent_of_basis_change sp
  choose d m using fun i => Set.mem_iUnion.1 (m i)
  obtain ⟨ω, f⟩ : ∃ ω, ∀ i, ω *ᵥ Pᵀ i = d i • Pᵀ i := ⟨P * diagonal d * P', (mul_diagonal_iff_mulVec_cols _ _ _).1 (by rw [mul_assoc, mul_eq_one_comm.1 e, mul_one])⟩
  have a : ∀ l, structureMatrix3 c k (Pᵀ l) * ω = d l • structureMatrix3 c k (Pᵀ l) := fun l => ext_of_mulVec_columns e fun i => by
    rw [← mulVec_mulVec, f, mulVec_smul, smul_mulVec]
    exact (eq_or_ne (d l) (d i)).elim (fun p => by rw [p]) fun p => by rw [cm _ _ p _ (m l) _ (m i), smul_zero, smul_zero]
  have b : ∀ μ w, (∀ l, d l ≠ μ → structureMatrix3 c k (Pᵀ l) *ᵥ w = 0) → ω *ᵥ w = μ • w := fun μ w p => sub_eq_zero.1 (h.inj _ (ext_of_mulVec_columns e fun l => by
    rw [zero_mulVec]
    refine h.swapLabel ?_
    rw [mulVec_sub, mulVec_mulVec, a, smul_mulVec, mulVec_smul, ← sub_smul]
    exact smul_eq_zero.2 ((eq_or_ne (d l) μ).imp sub_eq_zero.2 (p l))))
  refine ⟨ω, P, P', d, e, m, fun μ v p => b μ v fun l q => cm _ _ q _ (m l) _ p, fun x => ?_⟩
  rw [← one_mulVec x, ← e, ← mulVec_mulVec, mulVec_eq_sum_cols, structureMatrix_eq_linear, map_sum]
  refine Commute.sum_right _ _ _ fun l _ => ?_
  rw [map_smul]
  refine Commute.smul_right (((a l).trans (ext_of_mulVec_columns e fun i => ?_)).symm :) _
  rw [smul_mulVec, ← mulVec_mulVec]
  refine (b _ _ fun j q => (eq_or_ne (d l) (d i)).elim (fun p => ?_) fun p => by rw [cm _ _ p _ (m l) _ (m i), mulVec_zero]).symm
  rw [h.base_scale_input, cm _ _ q _ (m j) _ (m l), cm _ _ (p ▸ q) _ (m j) _ (m i), structureMatrix_eq_linear, map_zero, zero_mulVec, mulVec_zero, add_zero]
theorem IsLieStructure.semisimple_map_of_toral_element [Algebra K k] [IsAlgClosed k] {𝔱 : Submodule K (ι → K)} (structureMatrix_mulVec_eq_zero : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, structureMatrix3 c K a *ᵥ b = 0)
    (left_combined_of_linear_input : ∀ x, (∀ a ∈ 𝔱, structureMatrix3 c K a *ᵥ x ∈ 𝔱) → x ∈ 𝔱) {a} (m : a ∈ 𝔱) : IsSemisimpleMatrix ((structureMatrix3 c K a).map (algebraMap K k)) := by
  obtain ⟨P, P', d, e, f, -⟩ := h.exists_simultaneous_diagonalization2 (ex k 𝔱) (h.structureMatrix_mulVec_eq_zero_extend structureMatrix_mulVec_eq_zero) fun x p => mem_extension_iff_dual_comp_mem.2 fun φ => left_combined_of_linear_input _ fun a q => by
    rw [← dual_comp_mulVec_map, ad_map_ringHom]; exact mem_extension_iff_dual_comp_mem.1 (p _ (mem_extend q)) φ
  rw [ad_map_ringHom]; exact semisimple_of_diagonalizable e (f ⟨_, mem_extend m⟩)
theorem IsLieStructure.mem_engel_iff_pow_mulVec {x v : LieCarrier h K} : v ∈ engel K x ↔ ∃ M : ℕ, structureMatrix3 c K x ^ M *ᵥ v = 0 :=
  (mem_engel_iff K x v).trans (exists_congr fun M => Eq.congr_left (LinearMap.congr_fun (toLin'_pow (structureMatrix3 c K x) M).symm v))
theorem IsLieStructure.hMin2 [Algebra K k] [IsAlgClosed k] {U : Submodule K (ι → K)} {Ω : Set (Matrix ι ι K)} (sp : ⊤ ≤ orbitSpan Ω U)
    (cm : ∀ ω ∈ Ω, ∀ x, ω * structureMatrix3 c K x = structureMatrix3 c K x * ω) (sub : ∀ x ∈ U, ∀ y ∈ U, structureMatrix3 c K x *ᵥ y ∈ U) {a}
    (s : IsSemisimpleMatrix (structureMatrix3 c K a)) (st : ∀ y ∈ U, structureMatrix3 c K a *ᵥ y ∈ U) : ∃ x, (∀ y ∈ U, structureMatrix3 c K x *ᵥ y ∈ U) ∧ structureMatrix3 c K x *ᵥ a = 0 ∧
      IsSemisimpleMatrix ((structureMatrix3 c K x).map (algebraMap K k)) ∧ ∀ b b', structureMatrix3 c K x *ᵥ b = 0 → structureMatrix3 c K x *ᵥ b' = 0 → structureMatrix3 c K b *ᵥ b' = 0 := by
  let U' : LieSubalgebra K (LieCarrier h K) := ⟨U, fun a b => sub _ a _ b⟩
  let Z : LieSubalgebra K (LieCarrier h K) := U'.normalizer ⊓ ⟨LinearMap.ker (structureMatrix3 c K a).mulVecLin, fun {x y} p q =>
    (h.base_scale_input a x y).trans (by rw [show structureMatrix3 c K a *ᵥ x = 0 from p, show structureMatrix3 c K a *ᵥ y = 0 from q, structureMatrix_eq_linear, map_zero, mulVec_zero, add_zero]; exact zero_mulVec _)⟩
  have hAMemZ : a ∈ Z := ⟨(mem_normalizer_iff U' a).2 st, h.structureMatrix_mulVec_self a⟩
  obtain ⟨x, hXMemZ, hEngelFinrankMin⟩ : ∃ x ∈ Z, ∀ y ∈ Z, finrank K (engel K x) ≤ finrank K (engel K y) :=
    ⟨_, Function.argminOn_mem (fun x : LieCarrier h K => finrank K (engel K x)) Z ⟨a, hAMemZ⟩, fun y p =>
      Function.argminOn_le (fun x : LieCarrier h K => finrank K (engel K x)) _ p⟩
  have xU := (mem_normalizer_iff U' x).1 hXMemZ.1
  have xa : structureMatrix3 c K x *ᵥ a = 0 := h.swapLabel hXMemZ.2
  have en := derive_indexed_scheme_bound Z hXMemZ hEngelFinrankMin
  have hAnnihilatesEngel : ∀ v ∈ engel K x, structureMatrix3 c K a *ᵥ v = 0 := fun v p =>
    (h.mem_engel_iff_pow_mulVec.1 (en a hAMemZ (h.mem_engel_iff_pow_mulVec.2 ⟨1, by rwa [pow_one]⟩) p)).elim fun _ => s.nsmul_eq_zero_of_mem_kernel
  let E : LieSubmodule K ↥(Z ⊓ engel K x) (LieCarrier h K) := ⟨(engel K x).toSubmodule, fun {u _} p => (engel K x).lie_mem u.2.2 p⟩
  have : LieModule.IsNilpotent ↥(Z ⊓ engel K x) E := (isNilpotent_iff_forall' (R := K)).2 fun u =>
    End.isNilpotent_iff_of_finite.2 fun v => ((mem_engel_iff K _ _).1 (en _ u.2.1 u.2.2 v.2)).imp fun M p =>
      Subtype.ext ((LieSubmodule.coe_toEnd_pow K _ _ E u v M).trans p)
  obtain ⟨N, hN⟩ := (LieSubmodule.isNilpotent_iff_exists_self_le_ucs E).1 this
  have w : ∀ j, ∀ v ∈ (⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (LieCarrier h K)).ucs j, (∀ ω ∈ Ω, (ω *ᵥ v : LieCarrier h K) ∈
      (⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (LieCarrier h K)).ucs j) ∧ ∀ z ∈ engel K x, structureMatrix3 c K z ^ j *ᵥ v = 0 := fun j => by
    induction j with
    | zero => rintro _ rfl; exact ⟨fun ω _ => mulVec_zero ω, fun _ _ => mulVec_zero _⟩
    | succ j ih =>
      simp only [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
      refine fun v p => ⟨fun ω q u => (congrArg (· ∈ _) ?_).mp ((ih _ (p u)).1 ω q), fun z q => ?_⟩
      · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (cm ω q u.1)).trans (mulVec_mulVec _ _ _).symm)
      refine (mulVec_mulVec _ _ _).symm.trans ((ih (structureMatrix3 c K z *ᵥ v) ?_).2 z q)
      obtain ⟨M, hM⟩ := h.mem_engel_iff_pow_mulVec.1 q
      refine orbitSpan_le (W := Submodule.comap ((mulVecBilin K K).flip v ∘ₗ structureMatrixLinear c K) ((⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (LieCarrier h K)).ucs j).toSubmodule) (fun ω r u t => ?_)
        (mem_nilpotentPart sp (fun ω r => cm ω r x) xU hM)
      have t' := h.mem_engel_iff_pow_mulVec.2 t.2
      exact (congrArg (· ∈ _) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (h.structureMatrix_mulVec_of_commute (cm ω r) u).symm))).mp
        ((ih _ (p ⟨u, ⟨U'.le_normalizer t.1, hAnnihilatesEngel u t'⟩, t'⟩)).1 ω r)
  have : (engel K x).IsCartanSubalgebra := ⟨isNilpotent_of_forall_le_engel _ fun z p v q => h.mem_engel_iff_pow_mulVec.2 ⟨N, (w N v (hN q)).2 z p⟩,
    normalizer_engel K x⟩
  have structureMatrix_mulVec_eq_zero : ∀ b ∈ engel K x, ∀ b' ∈ engel K x, structureMatrix3 c K b *ᵥ b' = 0 := fun b p b' q =>
    congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, p⟩ ⟨b', q⟩)
  exact ⟨x, xU, xa, h.semisimple_map_of_toral_element (𝔱 := (engel K x).toSubmodule) structureMatrix_mulVec_eq_zero (fun y p => (normalizer_engel K x).le ((mem_normalizer_iff' (engel K x) y).2 p))
    (self_mem_engel K x), fun b b' p q => structureMatrix_mulVec_eq_zero b (h.mem_engel_iff_pow_mulVec.2 ⟨1, by rwa [pow_one]⟩) b' (h.mem_engel_iff_pow_mulVec.2 ⟨1, by rwa [pow_one]⟩)⟩
omit h in
theorem hFinMod [Algebra K k] {μ : k} {p q : K[X]} (i : IsIntegral K μ) (e : aeval μ p = aeval μ q) : p %ₘ minpoly K μ = q %ₘ minpoly K μ :=
  modByMonic_eq_of_dvd_sub (minpoly.monic i) (minpoly.dvd K μ (by rw [map_sub, e, sub_self]))
theorem IsLieStructure.exists_integral_semisimple_same_kernel [Algebra K k] [IsAlgClosed k] [IsGalois K k] {ω : Matrix ι ι K} (cm : ∀ x, ω * structureMatrix3 c K x = structureMatrix3 c K x * ω)
    (hsCard : IsSemisimpleMatrix (ω.map (algebraMap K k))) {a} (s : IsSemisimpleMatrix ((structureMatrix3 c K a).map (algebraMap K k))) {f : K[X]} (z : aeval (structureMatrix3 c K a) f = 0)
    (exists_iterated_contraction : ∀ (μ α : k) (v : ι → k), v ≠ 0 → ω.map (algebraMap K k) *ᵥ v = μ • v → aeval α f = 0 → ∃ p : K[X], aeval μ p = α) :
    ∃ y, (∃ s : Finset ℤ, aeval (structureMatrix3 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ ∀ b, structureMatrix3 c K a *ᵥ b = 0 ↔ structureMatrix3 c K y *ᵥ b = 0 := by
  classical
  set φ := algebraMap K k
  have hOmegaCommutes : ∀ x, ω.map φ * structureMatrix3 c k x = structureMatrix3 c k x * ω.map φ := fun x =>
    extend_le (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft k (ω.map φ) ∘ₗ structureMatrixLinear c k) (LinearMap.mulRight k (ω.map φ) ∘ₗ structureMatrixLinear c k))
      (fun x _ => show _ * structureMatrix3 c k _ = structureMatrix3 c k _ * _ by simpa only [Matrix.map_mul, ad_map_ringHom] using congrArg (Matrix.map · φ) (cm x))
      (mem_extension_iff_dual_comp_mem.2 fun _ => trivial)
  obtain ⟨P, P', d, e, g⟩ := exists_simultaneous_diagonalization3 ![ω.map φ, (structureMatrix3 c K a).map φ] (by simp [Fin.forall_fin_two, ad_map_ringHom, hOmegaCommutes]) (by simp [s, hsCard])
  have hOmegaMulP : ω.map φ * P = _ := g 0
  have g1 : (structureMatrix3 c K a).map φ * P = _ := g 1
  generalize d 0 = μ, d 1 = α at hOmegaMulP g1
  choose p hp using fun i => exists_iterated_contraction (μ i) (α i) _ (transpose_row_ne_zero e i) ((mul_diagonal_iff_mulVec_cols _ _ _).1 hOmegaMulP i)
    (eval_map_algebraMap f (α i) ▸ (aeval_eq_zero_iff_eval_diagonal e g1).1 (by rw [← aeval_map, z, Matrix.map_zero _ (map_zero _)]) i)
  have it := Algebra.IsIntegral.isIntegral (R := K) (A := k)
  obtain ⟨l, hl⟩ := lam fun i => p i %ₘ minpoly K (μ i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => l (p i %ₘ minpoly K (μ i))
  choose n hn using hb
  replace hn : ∀ i, (n i : k) = ((b.1 • l (p i %ₘ minpoly K (μ i)) : ℚ) : k) := fun i => by rw [← hn]; simp
  obtain ⟨y, hy⟩ := h.intervalGrading e (d := fun i => (n i : k)) fun i a' b' q => by
    have e1 : μ a' = μ b' := by simpa using partitionEntropy e hOmegaMulP (u := 1) (v := 0) (by simp [hOmegaCommutes]) q
    have e2 : μ a' = μ i := by
      simpa using partitionEntropy e hOmegaMulP (u := 0) (v := μ i) (by rw [← h.structureMatrix_mulVec_of_commute hOmegaCommutes, (mul_diagonal_iff_mulVec_cols _ _ _).1 hOmegaMulP, structureMatrix_eq_linear, map_smul]; simp [structureMatrix_eq_linear]) q
    have hAlphaStep := partitionEntropy e g1 (u := 1) (v := α i) (by
      rw [one_smul, ← sub_eq_iff_eq_add', ad_map_ringHom, ← h.monoElt, ← ad_map_ringHom, (mul_diagonal_iff_mulVec_cols _ _ _).1 g1, structureMatrix_eq_linear, map_smul]; rfl) q
    rw [hn, hn, hn, ← Rat.cast_add, ← smul_add, ← l.map_add, ← e1, ← e2, ← add_modByMonic,
      hFinMod (it _) (q := p i + p b') (by rw [map_add, hp, hAlphaStep, one_mul, add_comm, ← hp, ← hp, ← e1, ← e2])]
  have t : ∀ τ : k ≃ₐ[K] k, τ ∘ y = y := fun τ => sub_eq_zero.1 (h.inj _ (by
    let ψ : k →+* k := τ
    have u : ∀ {M : Matrix ι ι k} {d} (_ : M * P = P * diagonal d) i, M.map ψ *ᵥ (P.map ψ)ᵀ i = ψ (d i) • (P.map ψ)ᵀ i := fun r i =>
      (map_comp_mulVec2 ψ _ (Pᵀ i)).symm.trans (by rw [(mul_diagonal_iff_mulVec_cols _ _ _).1 r]; ext; simp)
    have w : ∀ M : Matrix ι ι K, (M.map φ).map ψ = M.map φ := fun M => Matrix.ext fun _ _ => τ.commutes _
    rw [structureMatrix_eq_linear, map_sub, sub_eq_zero]
    refine ext_of_mulVec_columns (P := P.map ψ) (P' := P'.map ψ) (by rw [← Matrix.map_mul, e]; simp) fun i =>
      (ad_map_ringHom ψ y ▸ u hy i).trans (coeffLift e hy fun j q => ?_).symm
    have e1 := co e hOmegaMulP (w ω ▸ u hOmegaMulP i) q
    have e2 := co e g1 (w _ ▸ u g1 i) q
    rw [map_intCast, hn, hn, hFinMod (it _) (q := p i) (by rw [hp, e1, e2, ← hp]; exact (aeval_algHom_apply τ _ _).symm), e1]
    exact congrArg (fun m => ((b.1 • l (p i %ₘ m) : ℚ) : k)) (minpoly.algEquiv_eq τ _)))
  choose x hx using fun i => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (y i)).2 fun τ => congrFun (t τ) i)
  obtain rfl : φ ∘ x = y := funext hx
  rw [← ad_map_ringHom] at hy
  have q : ∀ i, α i = 0 ↔ (n i : k) = 0 := fun i => by
    rw [hn, Rat.cast_eq_zero, smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero b)]
    refine ⟨fun r => by rw [hFinMod (it _) (q := 0) (by rw [hp, r, map_zero]), zero_modByMonic, map_zero], fun r => by_contra fun w =>
      hl i (fun m m0 => smul_ne_zero m0.ne' fun u => w ?_) r⟩
    rw [← hp, ← aeval_modByMonic_eq_self_of_root (minpoly.aeval K (μ i)), u, map_zero]
  refine ⟨x, ⟨Finset.univ.image n, Matrix.map_injective φ.injective ?_⟩, fun v => ⟨fun r => (down2 φ).1 (mulVec_eq_zero_of_diag_zero_imp e g1 hy (fun i => (q i).1)
    ((down2 φ).2 r)), fun r => (down2 φ).1 (mulVec_eq_zero_of_diag_zero_imp e hy g1 (fun i => (q i).2) ((down2 φ).2 r))⟩⟩
  beta_reduce
  rw [← aeval_map_algebraMap K (structureMatrix3 c K x), aeval_map, Matrix.map_zero _ (map_zero φ)]
  refine (aeval_eq_zero_iff_eval_diagonal e hy).2 fun i => ?_
  simp only [Polynomial.map_prod, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem n (Finset.mem_univ i)) (by simp)

end PureShimura2.BinaryField
