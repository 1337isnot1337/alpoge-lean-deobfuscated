/- Reading edition
Studies parametrized curves compatible with iterated power maps, producing nontrivial root
of unity symmetries and showing such symmetric linear changes are monomial up to
permutation.
-/

import P.AdditionalResults.B.BinaryJacobianAndPowerMapNormalForm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.TailControl
open MvPolynomial IntermediateField ArithmeticBackground Matrix SupplementaryConditions.TraceForms
open SupplementaryConditions.W (coeffMap5 mapAut_up_comm isMember_mapAut eval_comp_mapAut eval_pullback baseChange11 map_form_and_totalDegree)
noncomputable section
def ParametrizationQuotientProperty : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] m (ι : Fin 3 → ArithmeticCompatibleForms K 1) q, pairConsistencyIndicator m ι q → ∃ (A B : ArithmeticCompatibleForms K 2) (n : ℕ),
  A.IsHomogeneous n ∧ B.IsHomogeneous n ∧ ¬ q ∣ A ∧ X 0 * bind₁ ι A = X 1 * bind₁ ι B
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : HomogeneousSelfMap κ 2} {b m m' e : ℕ} {ι ι' : Fin 3 → ArithmeticCompatibleForms K 1} {q q' : ArithmeticCompatibleForms K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem inj (I : ParametrizationQuotientProperty) (B : CurveParamFacts) (p : pairConsistencyIndicator m ι q) : ∃ Δ : ArithmeticCompatibleForms K 1, Δ ≠ 0 ∧ ∀ t t' : Fin 2 → W, aeval t Δ ≠ 0 →
    point2 ι t' = point2 ι t → t' 0 * t 1 = t' 1 * t 0 := by
  obtain ⟨A, A', n, a, -, d, e⟩ := I K m ι q p
  refine ⟨_, mt ((B K m ι q p).1 A (CoordDual.of_homogeneous_ne_zero a fun z => d (z ▸ dvd_zero q)).1).1 d, fun t t' h h' => ?_⟩
  have k : ∀ s : Fin 2 → W, s 0 * aeval (point2 ι s) A = s 1 * aeval (point2 ι s) A' := fun s : Fin (1 + 1) → W => by
    have := congrArg (aeval s) e
    rw [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
    exact this
  have := k t'
  rw [h'] at this
  exact mul_right_cancel₀ (b := aeval (point2 ι t) A) (fun z => h ((aeval_bind₁ _ _ _).trans z))
    (by linear_combination t 1 * this - t' 1 * k t)
theorem ev (h : g.map_mem2 ι = fun i => bind₁ (fun k => X k ^ e) (ι' i)) (s : Fin 2 → W) : g.map_mem2 (point2 ι s) = point2 ι' (s ^ e) :=
  (map_comp_algHom g ((aeval s : ArithmeticCompatibleForms K 1 →ₐ[K] W).restrictScalars κ) ι).trans (_root_.funext fun i =>
    (congrArg (aeval s : ArithmeticCompatibleForms K 1 →ₐ[K] W) (congrFun h i)).trans ((aeval_bind₁ s _ _).trans
      (congrArg (fun y : Fin 2 → W => aeval y (ι' i)) (_root_.funext fun k =>
        (map_pow _ _ _).trans (congrArg (· ^ e) (aeval_X _ _))))))
theorem exists_root_of_pow_eq (e0 : 0 < e) (s : Fin 2 → W) : ∃ r, r ^ e = s :=
  ⟨_, funext fun i => (IsAlgClosed.exists_pow_nat_eq (s i) e0).choose_spec⟩
theorem on (p : pairConsistencyIndicator m ι q) (s : Fin 2 → W) : eval (point2 ι s) (map (algebraMap K W) q) = 0 :=
  (eval_map _ _ _).trans ((aeval_bind₁ s ι q).symm.trans (by rw [p.on, map_zero]))
theorem param_map (ι : Fin 3 → ArithmeticCompatibleForms K 1) (s : Fin 2 → W) : point2 (fun i => map (algebraMap K W) (ι i)) s = point2 ι s :=
  funext fun _ => aeval_map_algebraMap W s _
theorem smul_mem_image (p : pairConsistencyIndicator m ι q) {S : Set (Fin 2 → W)} (h : ∀ c : W, ∀ s ∈ S, c • s ∈ S) (c : W) : ∀ y ∈ point2 ι '' S, c • y ∈ point2 ι '' S := by
  rintro _ ⟨s, a, rfl⟩
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (degree_pos7 p)
  exact ⟨_, h c s a, param_smul p.hom.1 c s⟩
theorem form_and_totalDegree (p : pairConsistencyIndicator m ι q) : CoordDual q ∧ q.totalDegree = m := CoordDual.of_homogeneous_ne_zero p.hom.2 p.prime.ne_zero
theorem exists_root_of_unity_symmetry (d2 : 2 ≤ f.d) (w : HasBoundedPullbacks f b ι) (l : ℕ) (e0 : 0 < e) {J : (Fin 2 → W) → Fin 3 → W}
    (h : ∀ s, (f.pow l).map_mem2 (point2 ι s) = J (s ^ e)) :
    ∃ (n : ℕ) (ζ : W), ζ ≠ 1 ∧ ∀ i s, (f.pow n).map_mem2 (J (Pi.mulSingle i ζ * s)) = (f.pow n).map_mem2 (J s) := by
  obtain ⟨_, ι', _, E, -, -, a, k⟩ := w (l + e * b)
  have lt : e < E := Nat.lt_of_mul_lt_mul_right (((Nat.lt_pow_self d2).trans_le
    (Nat.pow_le_pow_right f.d_pos (Nat.le_add_left _ l))).trans_le a)
  haveI : NeZero (E : W) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot W E
  refine ⟨e * b, η ^ e, hη.pow_ne_one_of_pos_of_lt e0.ne' lt, fun i s => ?_⟩
  obtain ⟨r, rfl⟩ := exists_root_of_pow_eq e0 s
  rw [Pi.mulSingle_pow, ← mul_pow, ← h, ← h, ← HomogeneousSelfMap.comp_eval2, ← HomogeneousSelfMap.comp_eval2, ← HomogeneousSelfMap.pow_add2, ev k, ev k, mul_pow,
    ← Pi.mulSingle_pow, hη.pow_eq_one, Pi.mulSingle_one, one_mul]
theorem mono (I : ParametrizationQuotientProperty) (B : CurveParamFacts) (w : HasBoundedPullbacks f b ι) (ht : AlgebraicIndependent K t) {M : Matrix (Fin 2) (Fin 2) W}
    (M0 : M.det ≠ 0) {z : Fin 2 → W} (z0 : z 0 ≠ z 1) (n : ℕ)
    (h : ∀ s, (f.pow n).map_mem2 (point2 ι (M *ᵥ (z * s))) = (f.pow n).map_mem2 (point2 ι (M *ᵥ s))) :
    ∃ (π : Equiv.Perm (Fin 2)) (μ : Fin 2 → W), ∀ s i, (M *ᵥ s) i = μ i * s (π i) := by
  obtain ⟨_, ι', _, E, -, p, a, k⟩ := w n
  have hEPos : 0 < E := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos n).trans_le a)
  obtain ⟨Δ, hDeltaProp, hΔ⟩ := inj (W := W) I B p
  obtain ⟨N, hN⟩ : ∃ N, N * M = M * diagonal z := ⟨_, nonsing_inv_mul_cancel_right M _ M0.isUnit⟩
  have u : ∀ r : Fin 2 → W, eval r (aeval (fun k => (X k ^ E : ArithmeticCompatibleForms W 1)) Δ) = aeval (r ^ E) Δ := fun r =>
    (comp_aeval_apply _ ((aeval r).restrictScalars K) Δ).trans (congrArg (aeval · Δ) (funext fun i => by simp))
  have v : ∀ r : Fin 2 → W, eval r (N.toMvPolynomial 0 ^ E * X 1 ^ E - N.toMvPolynomial 1 ^ E * X 0 ^ E)
      = (N *ᵥ r) 0 ^ E * r 1 ^ E - (N *ᵥ r) 1 ^ E * r 0 ^ E := fun r => by
    simp only [map_sub, map_mul, map_pow, eval_X, toMvPolynomial_eval_eq_apply]
  obtain ⟨r, rfl⟩ := exists_root_of_pow_eq hEPos t
  rw [(mul_eq_zero.1 (MvPolynomial.funext (p := aeval (fun k => (X k ^ E : ArithmeticCompatibleForms W 1)) Δ *
    (N.toMvPolynomial 0 ^ E * X 1 ^ E - N.toMvPolynomial 1 ^ E * X 0 ^ E)) (q := 0) fun r => by
      obtain ⟨s, rfl⟩ := (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 M0.isUnit)) r
      rw [map_mul, map_zero, u, v, mul_eq_zero, or_iff_not_imp_left]
      exact fun c => sub_eq_zero.2 (hΔ _ ((N *ᵥ M *ᵥ s) ^ E) c (by
        rw [← ev k, ← ev k, ← h, mulVec_mulVec, hN, ← mulVec_mulVec]
        exact congrArg (fun y => (f.pow n).map_mem2 (point2 ι (M *ᵥ y))) (funext (mulVec_diagonal z s)))))).resolve_left
    fun c => hDeltaProp (ht.eq_zero_of_aeval_eq_zero _ ((u r).symm.trans (by rw [c, map_zero])))] at v
  have n0 : N 0 1 = 0 := by simpa [mulVec, dotProduct, hEPos.ne'] using (v ![0, 1]).symm
  have n1 : N 1 0 = 0 := by simpa [mulVec, dotProduct, hEPos.ne'] using (v ![1, 0]).symm
  have c : ∀ i j, N i 0 * M 0 j + N i 1 * M 1 j = M i j * z j := fun i j => by
    rw [← mul_diagonal, ← hN, mul_apply, Fin.sum_univ_two]
  have a0 : M 0 0 * M 0 1 = 0 := (mul_eq_zero.1 (by
    linear_combination M 0 0 * c 0 1 - M 0 1 * c 0 0 + (M 0 1 * M 1 0 - M 0 0 * M 1 1) * n0)).resolve_right (sub_ne_zero.2 z0)
  have a1 : M 1 0 * M 1 1 = 0 := (mul_eq_zero.1 (by
    linear_combination M 1 0 * c 1 1 - M 1 1 * c 1 0 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) * n1)).resolve_right (sub_ne_zero.2 z0)
  rw [det_fin_two] at M0
  rcases mul_eq_zero.1 a0 with a0 | a0 <;> rcases mul_eq_zero.1 a1 with a1 | a1
  · simp [a0, a1] at M0
  · exact ⟨Equiv.swap 0 1, ![M 0 1, M 1 0], fun s => Fin.forall_fin_two.2 (by simp [mulVec, dotProduct, a0, a1])⟩
  · exact ⟨1, ![M 0 0, M 1 1], fun s => Fin.forall_fin_two.2 (by simp [mulVec, dotProduct, a0, a1])⟩
  · simp [a0, a1] at M0

end
end SupplementaryConditions.TailControl
