/- Reading edition
Defines vectors supported on chosen weights and their matrix stabilizers, then uses
leading principal minors along a cocharacter to build Bruhat style factorizations of
bracket preserving matrices into upper, Levi and upper parts.
-/

import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
variable {ν ρ : Fin l → ℤ} {Λ : AuxVar2 l} {S S' S'' : Set (Fin l → ℤ)} {g g' u : SquareMatrix n R} {y h d : Vec2 n R} {k : ℕ}

variable (H R) in
def supportedOn2 (S : Set (Fin l → ℤ)) : Submodule R (Vec2 n R) where
  carrier := {y | ∀ i, H.wt i ∉ S → y i = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (H R) in
def PrimeFieldClosure2 (S : Set (Fin l → ℤ)) : Submonoid (SquareMatrix n R) where
  carrier := {g | ∀ y ∈ supportedOn2 H R S, g *ᵥ y ∈ supportedOn2 H R S}
  one_mem' := fun y a => by rwa [one_mulVec]
  mul_mem' := fun a b y c => by rw [← mulVec_mulVec]; exact a _ (b y c)
theorem single_mem_supportedOn {b} (e : H.wt b ∈ S) : Pi.single b (1 : R) ∈ supportedOn2 H R S := fun _ f => Pi.single_eq_of_ne (fun g => f (by rwa [g])) _
theorem mulVec_mem_supportedOn_of_entries_zero (e : ∀ a b, H.wt a ∉ S' → H.wt b ∈ S → g a b = 0) (hy : y ∈ supportedOn2 H R S) : g *ᵥ y ∈ supportedOn2 H R S' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_left (e a b f c) _) fun c => mul_eq_zero_of_right _ (hy b c)
theorem mem_stabilizer_iff_entries_zero : g ∈ PrimeFieldClosure2 H R S ↔ ∀ a b, H.wt a ∉ S → H.wt b ∈ S → g a b = 0 :=
  ⟨fun e a b c f => by simpa using e _ (single_mem_supportedOn f) a c, fun e _ => mulVec_mem_supportedOn_of_entries_zero e⟩
theorem mulVec_mem_supportedOn_of_graded (hg : g ∈ TaggedSlotIndex H R S) (hy : y ∈ supportedOn2 H R S') (e : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : g *ᵥ y ∈ supportedOn2 H R S'' :=
  mulVec_mem_supportedOn_of_entries_zero (fun a b c f => hg a b fun t => c (sub_add_cancel (H.wt a) _ ▸ e _ t _ f)) hy
theorem exists_projection_supportedOn (S) (y : Vec2 n R) : ∃ v ∈ supportedOn2 H R S, v - y ∈ supportedOn2 H R Sᶜ ∧ ∀ S', y ∈ supportedOn2 H R S' → v ∈ supportedOn2 H R S' := by
  classical
  exact ⟨fun i => if H.wt i ∈ S then y i else 0, fun i a => if_neg a, fun i a => by simp [not_not.1 a], fun S' a i b => by simp [a i b]⟩
theorem eq_zero_of_mem_support_and_compl (a : y ∈ supportedOn2 H R S) (b : y ∈ supportedOn2 H R Sᶜ) : y = 0 := funext fun i => (em _).elim (fun c => b i (not_not.2 c)) (a i)
def positiveHalfspace (ν : Fin l → ℤ) : Set (Fin l → ℤ) := {v | 0 < v ⬝ᵥ ν}
def natSmulCancels (ν : Fin l → ℤ) : AddSubmonoid (Fin l → ℤ) where
  carrier := {v | 0 ≤ v ⬝ᵥ ν}
  zero_mem' := (zero_dotProduct ν).ge
  add_mem' := fun {a b} c e => (add_nonneg c e).trans_eq (add_dotProduct a b ν).symm
theorem mem_stabilizers_of_nonneg_graded (hg : g ∈ TaggedSlotIndex H R (natSmulCancels ν)) : g ∈ PrimeFieldClosure2 H R (positiveHalfspace ν) ∧ g ∈ PrimeFieldClosure2 H R (positiveHalfspace (-ν))ᶜ :=
  ⟨fun _ a => mulVec_mem_supportedOn_of_graded hg a fun v b w c => (add_pos_of_nonneg_of_pos b c).trans_eq (add_dotProduct v w ν).symm,
    fun _ a => mulVec_mem_supportedOn_of_graded hg a fun v b w c => by
      have : 0 ≤ v ⬝ᵥ ν := b
      simp only [positiveHalfspace, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg, add_dotProduct] at c ⊢; omega⟩
theorem TaggedIndex.upper_mem_nonneg_graded (γ : TaggedIndex H R) {A : Subring R} (hu : u ∈ Upper H Λ A ν) : u ∈ TaggedSlotIndex H R (natSmulCancels ν) := (γ.U_le_heightSubmodule (fun _ _ a => a.2.le) hu).2

theorem killingMatrix_mulVec_apply_eq_zero (hy : y ∈ supportedOn2 H R S) {a} (e : -H.wt a ∉ S) : (killingMatrix2 H.L R *ᵥ y) a = 0 := by
  rw [← single_one_dotProduct a (_ *ᵥ _), killing_eq_trace_ad_mul]
  exact Finset.sum_eq_zero fun b _ => mul_mem_graded_of_add_mem (S'' := {0}ᶜ) (ad_single_mem_graded (S := {H.wt a}) rfl) (ad_mem_graded_of_support hy)
    (by rintro _ rfl w c f; exact e (eq_neg_of_add_eq_zero_right f ▸ c)) b b (by simp)
theorem TaggedIndex.traceOrthogonal (γ : TaggedIndex H R) (hm : harm H.L g) (e : g * g' = 1) (s : ∀ w, w ∈ S' ↔ -w ∉ S) (k : g' ∈ PrimeFieldClosure2 H R S') : g ∈ PrimeFieldClosure2 H R S := fun y hy => by
  obtain ⟨v, v1, v2, -⟩ := exists_projection_supportedOn (H := H) S (g *ᵥ y)
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2) (a₂ := 0) (funext fun a => ?_) : v - g *ᵥ y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  by_cases f : -H.wt a ∈ S
  · exact killingMatrix_mulVec_apply_eq_zero v2 (not_not.2 f)
  rw [mulVec_sub, Pi.sub_apply, killingMatrix_mulVec_apply_eq_zero v1 f, zero_sub, neg_eq_zero, ← single_one_dotProduct a (_ *ᵥ _), ← one_mulVec (Pi.single a (1 : R)), ← e,
    ← mulVec_mulVec, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm.killingMatrix2 e]
  exact Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_right _ (killingMatrix_mulVec_apply_eq_zero hy ((s _).1 c)))
    fun c => mul_eq_zero_of_left (k _ (single_mem_supportedOn ((s _).2 f)) b c) _

theorem TaggedIndex.exists_upper_lifting_ad (γ : TaggedIndex H R) (hy : y ∈ supportedOn2 H R (affineLineGrading Λ ν k)) : ∃ u ∈ Upper H Λ ⊤ ν, u - 1 - ad H.L R y ∈ TaggedSlotIndex H R (affineLineGrading Λ ν (k + 1)) := by
  classical
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  let s := Finset.univ.filter fun i => H.wt i ∈ affineLineGrading Λ ν 0
  have h1 : ∀ i ∈ s.toList, H.wt i ∈ affineLineGrading Λ ν 0 := by simp [s]
  have := (γ.product_increment_mem_level hS h1 0 hy).2
  rw [zero_add, show F H s.toList (0 : Vec2 n R) = 1 by simp [F, rootElt_zero], ← List.sum_toFinset _ s.nodup_toList,
    Finset.sum_subset (Finset.subset_univ _) fun i _ c => by
      rw [hy i fun a => c (by simpa [s] using ⟨a.1, (Int.natCast_nonneg k).trans_lt a.2⟩), zero_smul], ← ad_mulVec_eq_conj] at this
  exact ⟨_, γ.mem_upper_iff.2 (γ.product_mem_and_invertible hS h1 y).1, this⟩
theorem TaggedIndex.exists_integral_conjugate (γ : TaggedIndex H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ supportedOn2 H R {0}) (hu : ∀ a, H.wt a ∈ affineLineGrading Λ ν 0 → IsUnit (d a))
    (hy : y - h ∈ supportedOn2 H R (affineLineGrading Λ ν 0)) : ∃ u ∈ Upper H Λ ⊤ ν, u *ᵥ y = h := by
  have : ∀ k, ∃ u ∈ Upper H Λ ⊤ ν, u *ᵥ y - h ∈ supportedOn2 H R (affineLineGrading Λ ν k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by rwa [one_mulVec]⟩
    | succ k ih =>
      obtain ⟨u, u1, hLeMul3⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at hLeMul3
      obtain ⟨t, t1, t2⟩ := γ.exists_upper_lifting_ad (y := fun a => Ring.inverse (d a) * w a) fun a b => mul_eq_zero_of_right _ (hLeMul3 a b)
      refine ⟨_, mul_mem t1 u1, ?_⟩
      convert add_mem (mulVec_mem_supportedOn_of_graded t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (mulVec_mem_supportedOn_of_graded (γ.mem_upper_iff.1 t1).2 hLeMul3 fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ affineLineGrading Λ ν (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_mulVec _ (ad _ _ _), ad_mul_vec_antisymm, hd, show diagonal d *ᵥ _ = w from funext fun a => ?_]
      · simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
      by_cases f : H.wt a ∈ affineLineGrading Λ ν k
      · rw [mulVec_diagonal, Ring.mul_inverse_cancel_left _ _ (hu a ⟨f.1, (Int.natCast_nonneg k).trans_lt f.2⟩)]
      · simp [mulVec_diagonal, hLeMul3 a f]
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ν).toNat
  exact (this k).imp fun u a => ⟨a.1, sub_eq_zero.1 (funext fun b => a.2 b fun c => by have := c.2; have := hk b; omega)⟩
theorem IsGoodRing.reg2 (γ : IsGoodRing H R) : ∃ h d : Vec2 n R, ad H.L R h = diagonal d ∧ h ∈ supportedOn2 H R {0} ∧ (∀ a, H.wt a ≠ 0 → IsUnit (d a)) ∧
    ∀ a b, H.wt a ≠ H.wt b → IsUnit (d a - d b) := by
  obtain ⟨μ, hμ⟩ := γ.sep
  obtain ⟨h, e⟩ := γ.tripleUltrafilter (ad_degree_commutator fun k => (μ k : R))
  refine ⟨h, fun a => ((H.wt a ⬝ᵥ μ : ℤ) : R), by simp [← e, degree4, dotProduct], fun _ => γ.apply_eq_zero_of_ad_mem (e ▸ degree_mem_weightZero _), fun a f => ?_,
    fun a b f => by simpa using hμ a b f⟩
  obtain ⟨b, _, _, c⟩ := γ.standard_statement.exists_sl2_data f
  have := hμ a b fun t => by have := c.hSum8; rw [← t, c.two] at this; omega
  rw [c.neg2, neg_dotProduct, sub_neg_eq_add, ← two_mul, Int.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem IsGoodRing.exists_upper_mul_mem_primeFieldClosure2 (γ : IsGoodRing H R) (hm : harm H.L g) (e : g * g' = 1) (hs : g ∈ TaggedSlotIndex H R Λ)
    (mulVec_surjective : ∀ v, ∃ y ∈ supportedOn2 H R (positiveHalfspace ν)ᶜ, g *ᵥ y - v ∈ supportedOn2 H R (positiveHalfspace ν)) (inj : ∀ y ∈ supportedOn2 H R (positiveHalfspace ν)ᶜ, g *ᵥ y ∈ supportedOn2 H R (positiveHalfspace ν) → y = 0) :
    ∃ u ∈ Upper H Λ ⊤ ν, ∃ u' ∈ Upper H Λ ⊤ ν, u * u' = 1 ∧ u * g ∈ PrimeFieldClosure2 H R (positiveHalfspace ν)ᶜ ∧ g' * u' ∈ PrimeFieldClosure2 H R (positiveHalfspace ν)ᶜ := by
  obtain ⟨h, d, hd, h0, d1, d2⟩ := γ.reg2
  obtain ⟨periodPair, a1, a2⟩ := mulVec_surjective h
  obtain ⟨y, hyMem, hyAux, hyBound⟩ := exists_projection_supportedOn (H := H) Λ periodPair
  obtain ⟨u, u1, hLeMul3⟩ := γ.exists_integral_conjugate (y := g *ᵥ y) (Λ := Λ) (ν := ν) hd h0 (fun a f => d1 a (ne_zero_of_mem_level f)) fun a f => by
    by_cases t : H.wt a ∈ Λ
    · rw [← sub_add_cancel y periodPair, mulVec_add, add_sub_assoc, Pi.add_apply, a2 a fun c => f ⟨t, c⟩, add_zero]
      exact mulVec_mem_supportedOn_of_graded (S'' := (Λ : Set _)ᶜ) hs hyAux (fun v c w p q => p ((add_mem_cancel_left c).1 q)) a (not_not.2 t)
    · rw [Pi.sub_apply, mulVec_mem_supportedOn_of_graded hs hyMem (fun _ p _ q => add_mem p q) a t, h0 a fun c => t (c ▸ zero_mem Λ), sub_zero]
  obtain ⟨u', hWeightOne2, u4, hInvMulU⟩ := γ.exists_inv_mem u1
  have e1 : g' * u' * (u * g) = 1 := by rw [mul_assoc, ← mul_assoc u', hInvMulU, one_mul, mul_eq_one_comm.1 e]
  have hComplementKernelTrivial : ∀ y ∈ supportedOn2 H R (positiveHalfspace ν)ᶜ, (u * g) *ᵥ y ∈ supportedOn2 H R (positiveHalfspace ν) → y = 0 := fun y a b => inj y a (by
    have := (mem_stabilizers_of_nonneg_graded (γ.upper_mem_nonneg_graded hWeightOne2)).1 _ b
    rwa [mulVec_mulVec, ← mul_assoc, hInvMulU, one_mul] at this)
  have k : g' * u' ∈ PrimeFieldClosure2 H R (positiveHalfspace ν)ᶜ := mem_stabilizer_iff_entries_zero.2 fun a b p q => by
    obtain ⟨z, hzMem, hzRelation⟩ := mulVec_surjective (u' *ᵥ Pi.single b 1)
    replace hzRelation := (mem_stabilizers_of_nonneg_graded (γ.upper_mem_nonneg_graded u1)).1 _ hzRelation
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, u4, one_mulVec] at hzRelation
    have hAdSubMulVecCoord : ∀ s, ((u * g) *ᵥ (ad H.L R y *ᵥ z - d b • z)) s = (d s - d b) * ((u * g) *ᵥ z - Pi.single b 1 : Vec2 n R) s := fun s => by
      rw [mulVec_sub, ((γ.mem_upper_iff.1 u1).1.mul hm).monoElt, ← mulVec_mulVec y, hLeMul3, hd, mulVec_smul]
      generalize (u * g) *ᵥ z = t
      by_cases f : s = b <;> simp [f, mulVec_diagonal, sub_mul]
    rw [hComplementKernelTrivial _ (sub_mem (mulVec_mem_supportedOn_of_graded (ad_mem_graded_of_support (hyBound _ a1)) hzMem fun v p w q => by
      simp only [positiveHalfspace, Set.mem_compl_iff, Set.mem_setOf_eq, add_dotProduct] at p q ⊢; omega) (Submodule.smul_mem _ _ hzMem))
      fun s f => by rw [hAdSubMulVecCoord, hzRelation s f, mul_zero], mulVec_zero] at hAdSubMulVecCoord
    have := congrArg ((g' * u') *ᵥ ·) (sub_eq_zero.1 (eq_zero_of_mem_support_and_compl hzRelation fun s f =>
      (d2 s b fun t => f (t ▸ q)).mul_right_eq_zero.1 (hAdSubMulVecCoord s).symm))
    simp only [mulVec_mulVec, e1, one_mulVec] at this
    simpa [hzMem a p] using (congrFun this a).symm
  refine ⟨u, u1, u', hWeightOne2, u4, fun z a => ?_, k⟩
  obtain ⟨v, v1, v2, -⟩ := exists_projection_supportedOn (H := H) (positiveHalfspace ν)ᶜ ((u * g) *ᵥ z)
  rwa [← sub_eq_zero.1 (hComplementKernelTrivial _ (sub_mem (k v v1) a) (by
    rwa [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec, ← compl_compl (positiveHalfspace ν)])), mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec]

theorem sum_eq_sum_nonneg_of_vanish_negative (f : Fin n → R) (e : ∀ b, H.wt b ∈ positiveHalfspace (-ν) → f b = 0) : ∑ b, f b = ∑ b : {b // 0 ≤ H.wt b ⬝ᵥ ν}, f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 ≤ H.wt b ⬝ᵥ ν) f,
    Finset.sum_eq_zero fun (b : {b // ¬0 ≤ H.wt b ⬝ᵥ ν}) _ => e b (by simpa [positiveHalfspace] using b.2), add_zero]
theorem not_mem_positiveHalfspace_neg_iff {v : Fin l → ℤ} : v ∉ positiveHalfspace (-ν) ↔ 0 ≤ v ⬝ᵥ ν := by simp [positiveHalfspace]
theorem lead_mul (e : g ∈ PrimeFieldClosure2 H R (positiveHalfspace (-ν)) ∨ g' ∈ PrimeFieldClosure2 H R (positiveHalfspace (-ν))ᶜ) : lead H ν (g * g') = lead H ν g * lead H ν g' := by
  rw [lead, lead, lead, ← det_mul]
  exact congrArg _ (Matrix.ext fun a b => sum_eq_sum_nonneg_of_vanish_negative _ fun c f => e.elim (fun e => mul_eq_zero_of_left (mem_stabilizer_iff_entries_zero.1 e _ _ (not_mem_positiveHalfspace_neg_iff.2 a.2) f) _)
    fun e => mul_eq_zero_of_right _ (mem_stabilizer_iff_entries_zero.1 e _ _ (not_not.2 f) (not_mem_positiveHalfspace_neg_iff.2 b.2)))
theorem lead_one : lead H ν (1 : SquareMatrix n R) = 1 := by rw [lead, submatrix_one _ Subtype.val_injective, det_one]
theorem isUnit_lead (e : g * g' = 1) (f : g ∈ PrimeFieldClosure2 H R (positiveHalfspace (-ν)) ∨ g ∈ PrimeFieldClosure2 H R (positiveHalfspace (-ν))ᶜ) : IsUnit (lead H ν g) :=
  f.elim (fun f => IsUnit.of_mul_eq_one _ (by rw [← lead_mul (Or.inl f), e, lead_one]))
    fun f => IsUnit.of_mul_eq_one_right _ (by rw [← lead_mul (Or.inr f), mul_eq_one_comm.1 e, lead_one])
theorem lead_map {R' : Type} [CommRing R'] (φ : R →+* R') (g : SquareMatrix n R) : φ (lead H ν g) = lead H ν (φ.mapMatrix g) :=
  φ.map_det _
theorem IsGoodRing.hundred_le_lam (γ : IsGoodRing H R) (hm : harm H.L g) (e : g * g' = 1) (hs : g ∈ TaggedSlotIndex H R Λ) (hs' : g' ∈ TaggedSlotIndex H R Λ) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ Upper H Λ ⊤ (-ν), ∃ u' ∈ Upper H Λ ⊤ ν, ∃ m, Lie.isAutomorphismMatrix H.L m ∧ g = u * m * u' ∧
      ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0 := by
  have l1 := (isUnit_iff_isUnit_det _).2 hl
  have hMulVecEqSubmatrix : ∀ y ∈ supportedOn2 H R (positiveHalfspace (-ν))ᶜ, ∀ a : {b // 0 ≤ H.wt b ⬝ᵥ ν}, (g *ᵥ y) a = (g.submatrix (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1)
      (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1) *ᵥ fun b => y b) a := fun y p a => sum_eq_sum_nonneg_of_vanish_negative _ fun b f => mul_eq_zero_of_right _ (p b (not_not.2 f))
  obtain ⟨u, u1, u', hLeMul3, hWeightOne2, k1_2, k2⟩ := γ.exists_upper_mul_mem_primeFieldClosure2 (ν := -ν) hm e hs (fun v => by
      obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 l1 fun b => v b
      have p : (fun b => if f : 0 ≤ H.wt b ⬝ᵥ ν then y ⟨b, f⟩ else 0) ∈ supportedOn2 H R (positiveHalfspace (-ν))ᶜ := fun b f => dif_neg (mt not_mem_positiveHalfspace_neg_iff.2 f)
      refine ⟨_, p, fun a f => sub_eq_zero.2 ((hMulVecEqSubmatrix _ p ⟨a, not_mem_positiveHalfspace_neg_iff.1 f⟩).trans ?_)⟩
      rw [show (fun b : {b // 0 ≤ H.wt b ⬝ᵥ ν} => _) = y from funext fun b => dif_pos b.2]
      exact congrFun hy _)
    fun y p q => eq_zero_of_mem_support_and_compl (fun a f => congrFun (mulVec_injective_of_isUnit l1 (a₁ := fun b => y b) (a₂ := 0) (funext fun b => by
      rw [← hMulVecEqSubmatrix y p, mulVec_zero]; exact q b (not_mem_positiveHalfspace_neg_iff.2 b.2))) ⟨a, not_mem_positiveHalfspace_neg_iff.1 f⟩) p
  have m1 := (γ.mem_upper_iff.1 u1).1.mul hm
  have e1 : u * g * (g' * u') = 1 := by rw [mul_assoc, ← mul_assoc g, e, one_mul, hWeightOne2]
  have e2 := mul_eq_one_comm.1 e1
  have hTraceOrthogonal := γ.traceOrthogonal (S := positiveHalfspace ν) m1 e1 (by simp [positiveHalfspace]) k2
  have hInvTraceOrthogonal := γ.traceOrthogonal (S := positiveHalfspace ν) (m1.inv2 e1) e2 (by simp [positiveHalfspace]) k1_2
  obtain ⟨w, hWidthBound, w', periodVector3, cube_apply_eq_zero, hProductCondition, hFactorCondition⟩ := γ.exists_upper_mul_mem_primeFieldClosure2 (ν := ν) (Λ := Λ) (m1.inv2 e1) e2
    (mul_mem_graded_of_add_mem hs' (γ.G_le_heightSubmodule (upper_le_G hLeMul3)).2 fun _ a _ b => add_mem a b) (fun v => by
      obtain ⟨y, a, b, -⟩ := exists_projection_supportedOn (H := H) (positiveHalfspace ν)ᶜ ((u * g) *ᵥ v)
      have := hInvTraceOrthogonal _ (compl_compl (positiveHalfspace ν) ▸ b)
      exact ⟨y, a, by rwa [mulVec_sub, mulVec_mulVec, e2, one_mulVec] at this⟩)
    fun y p q => eq_zero_of_mem_support_and_compl (by have := hTraceOrthogonal _ q; rwa [mulVec_mulVec, e1, one_mulVec] at this) p
  have rho_inv_mul_rho := m1.mul (γ.mem_upper_iff.1 periodVector3).1
  have hInvMulW := mul_eq_one_comm.1 cube_apply_eq_zero
  have hProductMulInv : u * g * w' * (w * (g' * u')) = 1 := by rw [mul_assoc, ← mul_assoc w', hInvMulW, one_mul, e1]
  refine ⟨u', hLeMul3, w, hWidthBound, _, ⟨IsUnit.of_mul_eq_one _ hProductMulInv, rho_inv_mul_rho⟩, by
    rw [mul_assoc, mul_assoc, hInvMulW, mul_one, ← mul_assoc, mul_eq_one_comm.1 hWeightOne2, one_mul], fun a b f => by_contra fun t => f ?_⟩
  have q := fun {S} (k : _ ∈ PrimeFieldClosure2 H R S) (p : H.wt b ∈ S) => (by_contra fun c => t (mem_stabilizer_iff_entries_zero.1 k a b c p) : H.wt a ∈ S)
  have hFactorAux := q hFactorCondition
  have hOrthogonalAux := q (γ.traceOrthogonal (S := positiveHalfspace (-ν)) rho_inv_mul_rho hProductMulInv (by simp [positiveHalfspace]) hProductCondition)
  have hLeftProductAux := q (mul_mem hTraceOrthogonal (mem_stabilizers_of_nonneg_graded (γ.upper_mem_nonneg_graded periodVector3)).1)
  have hRightProductAux := q (mul_mem k1_2 (mem_stabilizers_of_nonneg_graded (γ.upper_mem_nonneg_graded periodVector3)).2)
  simp only [positiveHalfspace, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg] at hFactorAux hOrthogonalAux hLeftProductAux hRightProductAux
  rcases lt_trichotomy (H.wt b ⬝ᵥ ν) 0 with c | c | c
  · rw [Int.sign_eq_neg_one_of_neg c, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [c, show H.wt a ⬝ᵥ ν = 0 by omega]
  · rw [Int.sign_eq_one_of_pos c, Int.sign_eq_one_of_pos (hLeftProductAux c)]
theorem TaggedIndex.hCardT (γ : TaggedIndex H R) {A : Subring R} {u' m : SquareMatrix n R} (hu : u ∈ Upper H Λ A (-ν)) (hu' : u' ∈ Upper H Λ A ν) (hm : IsUnit m)
    (e : ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0) : IsUnit (lead H ν (u * m * u')) := by
  have k1_2 := (mem_stabilizers_of_nonneg_graded (γ.upper_mem_nonneg_graded hu)).1
  have k2 := (mem_stabilizers_of_nonneg_graded (γ.upper_mem_nonneg_graded hu')).2
  rw [lead_mul (Or.inr k2), lead_mul (Or.inl k1_2)]
  exact ((isUnit_lead (γ.exists_inv_mem hu).choose_spec.2.1 (Or.inl k1_2)).mul (isUnit_lead hm.exists_right_inv.choose_spec (Or.inl
    (mem_stabilizer_iff_entries_zero.2 fun a b p q => e a b fun t => (not_mem_positiveHalfspace_neg_iff.1 p).not_gt (Int.sign_eq_neg_one_iff_neg.1 (t.trans
      (Int.sign_eq_neg_one_of_neg (by simpa [positiveHalfspace] using q)))))))).mul (isUnit_lead (γ.exists_inv_mem hu').choose_spec.2.1 (Or.inr k2))

theorem ad_eq_diagonal_of_weight_zero (hy : y ∈ supportedOn2 H R {0}) : ad H.L R y = diagonal fun a => ∑ i, y i * H.L.c i a a := by
  ext a b
  by_cases e : a = b
  · simp [e, ad, Matrix.sum_apply]
  rw [diagonal_apply_ne _ e, ad, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (H.isCartan i b f)
  simp [show H.L.c i a b = 0 by simpa [coeff_operator_eigen_eq, e] using (congrFun hz a).symm]
theorem TaggedIndex.upper_mulVec_weight_zero_coord (γ : TaggedIndex H R) (hu : u ∈ Upper H Λ ⊤ ν) (hy : y ∈ supportedOn2 H R {0}) {a} (e : H.wt a = 0) : (u *ᵥ y) a = y a := by
  simpa [sub_mulVec, sub_eq_zero] using mulVec_mem_supportedOn_of_graded (γ.mem_upper_iff.1 hu).2 hy (by rintro v b _ rfl; rwa [add_zero]) a fun c => ne_zero_of_mem_level c e
theorem IsGoodRing.hLiftCongr (γ : IsGoodRing H R) {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : harm H.L g) (e : g * g' = 1) (hs : g ∈ TaggedSlotIndex H R Λ) (hs' : g' ∈ TaggedSlotIndex H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ Upper H Λ ⊤ (-ρ), ∃ u' ∈ Upper H Λ ⊤ ρ, ∃ m, Lie.isAutomorphismMatrix H.L m ∧ g = u * m * u' ∧ m ∈ TaggedSlotIndex H R {0} := by
  obtain ⟨u, u1, w, hWidthBound, m, m1, rfl, rho_inv_mul_rho⟩ := γ.hundred_le_lam (ν := ρ) hm e hs hs' (isUnit_of_map_unit φ _ (by rw [lead_map, h1, lead_one]; exact isUnit_one))
  refine ⟨u, u1, w, hWidthBound, m, m1, rfl, fun a b f => ?_⟩
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.reg2
  obtain ⟨w', periodVector3, cube_apply_eq_zero, -⟩ := γ.exists_inv_mem hWidthBound
  have h2 : m *ᵥ h ∈ supportedOn2 H R {0} := mulVec_mem_supportedOn_of_entries_zero (fun a b p q => rho_inv_mul_rho a b (by simpa [show H.wt b = 0 from q] using r a p)) h0
  have h3 : ∀ i, φ ((m *ᵥ h) i) = φ (h i) := fun i => (em (H.wt i = 0)).elim (fun c => by
    rw [← γ.upper_mulVec_weight_zero_coord u1 h2 c, ← γ.upper_mulVec_weight_zero_coord periodVector3 h0 c, mulVec_mulVec, ← mul_one (u * m), ← cube_apply_eq_zero, ← mul_assoc, ← mulVec_mulVec,
      φ.map_mulVec, ← φ.mapMatrix_apply, h1, one_mulVec, Function.comp]) fun c => by rw [h2 i c, h0 i c]
  have h4 := congrFun₂ (m1.2 h) a b
  rw [ad_eq_diagonal_of_weight_zero h2, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at h4
  refine (isUnit_of_map_unit φ _ ?_).mul_right_eq_zero.1 h4
  convert (d2 a b (sub_ne_zero.1 f)).map φ using 1
  simp only [map_sub, congrFun (diagonal_injective (hd.symm.trans (ad_eq_diagonal_of_weight_zero h0))) a, map_sum, map_mul, h3]

end PureShimura2.FiniteGrowthAlgebra
