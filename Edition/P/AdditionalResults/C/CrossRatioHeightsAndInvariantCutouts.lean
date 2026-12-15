/- Reading edition
Bounds heights of cross-ratio products and form ratios, shows linear changes preserve
primality, and constructs forward-invariant subsets cut out in weight containing the zero
set of a polynomial.
-/

import P.AdditionalResults.C.ConicParametrizationAndMinorSelection
import P.AdditionalResults.D.DynamicalPrimeReductionStatements
import P.AdditionalResults.C.ChowFormsAndValuativeIncidence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.T
open SupplementaryConditions.K
open ArithmeticBackground (Qbar CoordDual)
open MvPolynomial hiding funext
open Matrix hiding map
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 PeriodicPointsDense PrimeDivisorDescent)
variable {K L : Type} [Field K] [Field L] {N e M : ℕ} {H : ℝ}

theorem IsAdmissibleExtension.cross3 {v : AbsoluteValue L ℝ} {w : ℝ} (h : IsAdmissibleExtension v w) (x y : CoordSpace L 1) :
    v (cross3 x y) ≤ w * ((⨆ s, v (x s)) * ⨆ s, v (y s)) := by
  have a : ∀ i j, v (x i * y j) ≤ (⨆ s, v (x s)) * ⨆ s, v (y s) := fun i j => (map_mul v _ _).trans_le (mul_le_mul
    (Finite.le_ciSup (fun s => v (x s)) i) (Finite.le_ciSup (fun s => v (y s)) j) (v.nonneg _)
    (Real.iSup_nonneg fun _ => v.nonneg _))
  rw [SupplementaryConditions.T.cross3, sub_eq_add_neg]
  exact h.add (a 0 1) ((v.map_neg _).trans_le (a 1 0))
theorem height_cross_ratio_products_le (y : Fin M × Fin 4 → CoordSpace Qbar 1) (hyPos : ∀ p, y p ≠ 0) (h : ∀ p, absLogHeight2 (y p) ≤ H) :
    absLogHeight2 ![∏ j, cross3 (y (j, 0)) (y (j, 2)) * cross3 (y (j, 1)) (y (j, 3)),
      ∏ j, cross3 (y (j, 0)) (y (j, 3)) * cross3 (y (j, 1)) (y (j, 2))] ≤ M * (2 + 4 * H) := by
  obtain ⟨L, _, _, j, x, -, e, -⟩ := SupplementaryConditions.X.exists_common_numberField (Function.uncurry y) (Function.uncurry y)
  obtain ⟨x, rfl⟩ : ∃ x : Fin M × Fin 4 → CoordSpace L 1, y = fun p => j ∘ x p :=
    ⟨fun p i => x (p, i), funext fun p => funext fun i => congrFun e (p, i)⟩
  have a := logHouse_le_of_place_bounds2 ![∏ l, cross3 (x (l, 0)) (x (l, 2)) * cross3 (x (l, 1)) (x (l, 3)),
      ∏ l, cross3 (x (l, 0)) (x (l, 3)) * cross3 (x (l, 1)) (x (l, 2))] x
    (fun p z => hyPos p (funext fun i => (congrArg j (congrFun z i)).trans (map_zero j))) (fun _ => 1) (2 * M) fun v w a => by
      have b : w ^ (2 * M) * ∏ p, (⨆ s, v (x p s)) ^ 1 = ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := by
        simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.prod_prod_type, pow_mul]
      rw [b]
      have k : ∀ a1 a2 a3 hModLt4 : Fin 4, (∀ u : Fin 4 → ℝ, ∏ k, u k = u a1 * u a2 * (u a3 * u hModLt4)) →
          v (∏ l, cross3 (x (l, a1)) (x (l, a2)) * cross3 (x (l, a3)) (x (l, hModLt4))) ≤
            ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := fun _ _ _ _ e => by
        rw [map_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
        rw [map_mul, e]
        exact (mul_le_mul (a.cross3 _ _) (a.cross3 _ _) (v.nonneg _) ((v.nonneg _).trans (a.cross3 _ _))).trans_eq (by ring)
      exact Fin.forall_fin_two.2 ⟨k 0 2 1 3 fun u => by rw [Fin.prod_univ_four]; ring,
        k 0 3 1 2 fun u => by rw [Fin.prod_univ_four]; ring⟩
  refine le_trans (le_of_eq (congrArg absLogHeight2 (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) (((SupplementaryConditions.X.absHeight_of_numberField j _).trans_le a).trans
    ((add_le_add_right (Finset.sum_le_card_nsmul _ _ H fun p _ => ?_) _).trans_eq ?_))
  · simp [cross3]
  · simp [cross3]
  · rw [Nat.cast_one, one_mul]
    exact (SupplementaryConditions.X.absHeight_of_numberField j _).symm.trans_le (h p)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
theorem height_ratio_eval_le {A B : ProjPolynomial Qbar 1} (a : A.IsHomogeneous M) (b : B.IsHomogeneous M)
    (h : ∀ r, eval r A * eval r B = 0 → absLogHeight2 r ≤ H) {t t' : CoordSpace Qbar 1} (t0 : t ≠ 0) (t1 : t' ≠ 0) (ht : absLogHeight2 t ≤ H)
    (ht' : absLogHeight2 t' ≤ H) : absLogHeight2 ![1, eval t A * eval t' B / (eval t B * eval t' A)] ≤ M * (2 + 4 * H) := by
  have H0 := (SupplementaryConditions.X.absHeight_nonneg t).trans ht
  obtain z | z := eq_or_ne (eval t B * eval t' A) 0
  · rw [z, div_zero, show ![(1 : Qbar), 0] = algebraMap ℚ Qbar ∘ ![1, 0] from
      funext (Fin.forall_fin_two.2 ⟨(map_one _).symm, (map_zero _).symm⟩), SupplementaryConditions.X.absHeight_of_numberField]
    refine (logHouse_le_of_signed_entries (x := (0 : Unit → ℚ) ^ 0) (Fin.forall_fin_two.2 ⟨.inr ⟨(), .inl (pow_zero _).symm⟩, .inl rfl⟩)).trans ?_
    rw [logHouse_pow, Nat.cast_zero, zero_mul]
    positivity
  have s : ∀ {G : ProjPolynomial Qbar 1} {u}, G.IsHomogeneous M → eval u G ≠ 0 → ∃ (c : Qbar) (r : Fin M → CoordSpace Qbar 1), c ≠ 0 ∧
      (∀ j, r j ≠ 0 ∧ eval (r j) G = 0) ∧ ∀ t, eval t G = c * ∏ j, cross3 t (r j) := fun {G u} g n => by
    obtain ⟨c, α, β, e⟩ := split g
    replace e : ∀ t, eval t G = c * ∏ j, cross3 t ![-β j, α j] := fun t =>
      (e t).trans (congrArg _ (Finset.prod_congr rfl fun j _ => by simp [cross3, mul_comm]))
    exact ⟨c, _, fun w => n (by rw [e, w, zero_mul]), fun j => ⟨fun w => n (by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w]; simp [cross3]), mul_zero]), by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (mul_comm _ _)), mul_zero]⟩, e⟩
  obtain ⟨c, r, c0, hLowerPos, e⟩ := s a (right_ne_zero_of_mul z)
  obtain ⟨c', r', c1, r1, e'⟩ := s b (left_ne_zero_of_mul z)
  refine le_of_eq_of_le ?_ (height_cross_ratio_products_le (fun p => ![t, t', r' p.1, r p.1] p.2) (fun ⟨j, k⟩ => ?_) fun ⟨j, k⟩ => ?_)
  · rw [← SupplementaryConditions.X.absHeight_smul _ z, ← SupplementaryConditions.X.absHeight_smul ![∏ _, _, _] (mul_ne_zero c0 c1)]
    refine congrArg absLogHeight2 (funext (Fin.forall_fin_two.2 ⟨(mul_one _).trans ?_, (mul_div_cancel₀ _ z).trans ?_⟩))
    · change _ = c * c' * ∏ j, cross3 t (r' j) * cross3 t' (r j)
      rw [e, e', Finset.prod_mul_distrib]; ring
    · change _ = c * c' * ∏ j, cross3 t (r j) * cross3 t' (r' j)
      rw [e, e', Finset.prod_mul_distrib]; ring
  · fin_cases k
    exacts [t0, t1, (r1 j).1, (hLowerPos j).1]
  · fin_cases k
    exacts [ht, ht', h _ (mul_eq_zero_of_right _ (r1 j).2), h _ (mul_eq_zero_of_left (hLowerPos j).2 _)]

theorem map_iterate_component (F : HomogeneousSelfMap K N e) (s : K →+* L) (l : ℕ) : ∀ i, map s ((F.ultrafilterProd l).F i) = ((F.map s).ultrafilterProd l).F i := by
  induction l with
  | zero => exact fun i => (map_pow _ _ _).trans (congrArg (· ^ 1) (map_X _ _))
  | succ l ih => exact fun i => (map_bind₁ _ _ _).trans (congrArg (bind₁ · _) (funext ih))
theorem preserves_pairing_of_additivity (F : HomogeneousSelfMap K N e) (h : 2 ≤ e) : ThetaHeights.HomogeneousSelfMap e F.F := ⟨h, F.hom, fun _ a => by_contra fun n => F.arithmeticAction_ne_zero n (funext a)⟩
theorem prime_bind_linear_change [Infinite K] (g : GL (Fin (N + 1)) K) {q : ProjPolynomial K N} (h : Prime q) : Prime (bind₁ (HomogeneousSelfMap.ratio_scalar_descends g).F q) :=
  have a : ∀ u v : GL (Fin (N + 1)) K, u.1 * v.1 = 1 → (bind₁ (HomogeneousSelfMap.ratio_scalar_descends v).F).comp (bind₁ (HomogeneousSelfMap.ratio_scalar_descends u).F) = AlgHom.id K _ :=
    fun u v w => AlgHom.ext fun A => MvPolynomial.funext fun y => by
      rw [AlgHom.comp_apply, HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, HomogeneousSelfMap.arithmeticAction_of_gl, HomogeneousSelfMap.arithmeticAction_of_gl, mulVec_mulVec, w, one_mulVec]; rfl
  (MulEquiv.prime_iff (AlgEquiv.ofAlgHom _ _ (a _ _ g.inv_mul) (a _ _ g.mul_inv))).2 h
def IsHomogeneousZeroLocus (k₀ : Subfield L) (g : GL (Fin 3) L) (p : CoordSpace L 2 → Prop) : Prop :=
  ∃ G : ProjPolynomial k₀ 2, CoordDual G ∧ ∀ y, eval (g.1 *ᵥ y) (map k₀.subtype G) = 0 ↔ p y
variable {k₀ : Subfield L} {g : GL (Fin 3) L}
theorem cutOutInWeight_false : IsHomogeneousZeroLocus k₀ g fun _ => False :=
  ⟨1, (CoordDual.of_homogeneous_ne_zero (isHomogeneous_one _ _) one_ne_zero).1, fun _ => by simp⟩
theorem IsHomogeneousZeroLocus.union3 {p q : CoordSpace L 2 → Prop} : IsHomogeneousZeroLocus k₀ g p → IsHomogeneousZeroLocus k₀ g q → IsHomogeneousZeroLocus k₀ g fun y => p y ∨ q y := fun ⟨G, a, b⟩ ⟨G', c, d⟩ =>
  ⟨G * G', a.mul c, fun y => by rw [map_mul, map_mul, mul_eq_zero, b, d]⟩
theorem exists_invariant_cutout (den : PeriodicPointsDense) (hRemaining3 : PrimeDivisorDescent) [IsAlgClosed K] [IsAlgClosed L] [CharZero L] [Algebra K L] (c : IsRelAlgClosed2 k₀)
    (f : ArithmeticBackground.HomogeneousSelfMap K 2) (d2 : 2 ≤ f.d)
    (h : ∀ (y : CoordSpace L 2) a b, b < a → f.map_mem2^[a] y = f.map_mem2^[b] y → ∀ i j, (g.1 *ᵥ y) i / (g.1 *ᵥ y) j ∈ k₀)
    (A : ProjPolynomial K 2) (hAPos10 : A ≠ 0) (hA : ∀ E, Prime E → E ∣ A → ∃ q m, TraceForms.IsPeriodic3 f q ∧ E ∣ (f.pow m).pull q) :
    ∃ p, IsHomogeneousZeroLocus k₀ g p ∧ (∀ y, p y → p (f.map_mem2 y)) ∧ ∀ y, aeval y A = 0 → p y := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : HomogeneousSelfMap L 2 f.d, Φ.act2 = f.map_mem2 := ⟨HomogeneousSelfMap.map ⟨f.F, f.hom, fun y a => by_contra fun n =>
    f.eval_ne_zero n (funext a)⟩ (algebraMap K L), funext fun y => funext fun i => eval_map _ _ _⟩
  have h' : ∀ (y : CoordSpace L 2) a b, b < a → Φ.act2^[a] y = Φ.act2^[b] y →
      ∃ (u : L) (x : CoordSpace k₀ 2), u ≠ 0 ∧ g.1 *ᵥ y = u • k₀.subtype ∘ x := fun y a b w w' => by
    obtain z | z := eq_or_ne (g.1 *ᵥ y) 0
    · exact ⟨1, 0, one_ne_zero, z.trans (one_smul _ _).symm⟩
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    exact ⟨_, fun i => ⟨_, h y a b w (hΦ ▸ w') i j⟩, z, funext fun i => (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨F, t, t0, hF⟩ := (Φ.conj g g).exists_factor_of_surjective k₀.subtype (generalPosition_iff.2 fun G m u _ w => by_contra fun n => by
    obtain ⟨y, a, b, hNonzero, e, z⟩ := den L _ _ _ (preserves_pairing_of_additivity Φ d2) _ ((HomogeneousSelfMap.ratio_scalar_descends g).bind_ne_zero_of_pos_degree one_pos
      ((map_ne_zero_iff _ (map_injective k₀.subtype k₀.subtype.injective)).2 n))
    obtain ⟨r, x, hLowerPos, hx⟩ := h' y a b hNonzero e
    obtain ⟨r', x', -, hx'⟩ := h' (Φ.act2 y) a b hNonzero (by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact congrArg _ e)
    rw [← HomogeneousSelfMap.conj_action Φ g g, hx, HomogeneousSelfMap.arithmeticAction_smul_apply] at hx'
    exact z (by rw [HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, HomogeneousSelfMap.arithmeticAction_of_gl, hx, eval_smul_of_isHomogeneous2 (u.map _), eval_map_comp2, w x ⟨_, x',
      ((eq_inv_smul_iff₀ (pow_ne_zero _ hLowerPos)).2 hx').trans (smul_smul _ _ _)⟩, map_zero, mul_zero])) fun _ a => a
  replace hF : ∀ y, (F.map k₀.subtype).act2 (g.1 *ᵥ y) = t • g.1 *ᵥ f.map_mem2 y := fun y => funext fun i => by
    rw [← hΦ, ← HomogeneousSelfMap.conj_action Φ g g]
    exact (congrArg _ (hF i)).trans ((map_mul _ _ _).trans (congrArg (· * _) (eval_C _)))
  have pre : ∀ p, IsHomogeneousZeroLocus k₀ g p → ∀ n, IsHomogeneousZeroLocus k₀ g fun y => ∃ i < n, p (f.map_mem2^[i] y) := fun p a n => by
    induction n with
    | zero => simpa using cutOutInWeight_false
    | succ n ih =>
      obtain ⟨G, b, b'⟩ := ih
      simp only [Nat.exists_lt_succ_left]
      refine a.union3 ⟨bind₁ F.F G, (CoordDual.of_homogeneous_ne_zero (b.2.aeval _ F.hom) (F.bind_ne_zero_of_pos_degree f.d_pos b.1)).1, fun y => ?_⟩
      refine Iff.trans ?_ (b' (f.map_mem2 y))
      rw [show map k₀.subtype (bind₁ F.F G) = bind₁ (F.map k₀.subtype).F (map k₀.subtype G) from map_bind₁ _ _ _,
        HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, hF, eval_smul_of_isHomogeneous2 (b.2.map _), mul_eq_zero, or_iff_right (pow_ne_zero _ t0)]
  have it : ∀ l, ∃ u : L, ∀ y, (F.map k₀.subtype).act2^[l] (g.1 *ᵥ y) = u • g.1 *ᵥ f.map_mem2^[l] y := fun l => by
    induction l with
    | zero => exact ⟨1, fun y => (one_smul _ _).symm⟩
    | succ l ih => exact ih.elim fun u e => ⟨_, fun y => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, HomogeneousSelfMap.arithmeticAction_smul_apply, hF, smul_smul]⟩
  have ev : ∀ y (q : ProjPolynomial K 2), eval (g.1 *ᵥ y) (bind₁ (HomogeneousSelfMap.ratio_scalar_descends g⁻¹).F (map (algebraMap K L) q)) = aeval y q := fun y q => by
    rw [HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, HomogeneousSelfMap.arithmeticAction_of_gl, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map, aeval_def]
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hAPos10 rfl).elim
  | h₂ A u => exact ⟨_, cutOutInWeight_false, fun _ => id, fun y => (u.map _).ne_zero⟩
  | h₃ A E a pE ih =>
    obtain ⟨p, p1, p2, hSpec⟩ := ih a fun E' b b' => hA E' b (b'.mul_left _)
    obtain ⟨q, m, ⟨hqProp, hmProp, l, hlProp, s, hInnerSpec⟩, s', hOuterSpec⟩ := hA E pE (dvd_mul_right _ _)
    have hPullFactor : ∀ n (x s : ProjPolynomial K 2), (f.pow n).pull q = x * s → ∀ y : CoordSpace L 2,
        aeval (f.map_mem2^[n] y) q = aeval y x * aeval y s := fun n x s e y => by
      rw [← f.pow_eval_eq_iterate, ← ArithmeticBackground.HomogeneousSelfMap.aeval_pull, e, map_mul]
    have u : (bind₁ (HomogeneousSelfMap.ratio_scalar_descends g⁻¹).F (map (algebraMap K L) q)).IsHomogeneous (1 * q.totalDegree) :=
      (hmProp.2.map (algebraMap K L)).aeval _ (HomogeneousSelfMap.ratio_scalar_descends g⁻¹).hom
    have v := prime_bind_linear_change g⁻¹ (BoundContext.ProjectiveIncidence.irreducible_map_of_isAlgClosed (L := L) hqProp.irreducible).prime
    obtain ⟨w, hw⟩ := it l
    obtain ⟨r, hLowerPos, hr⟩ := hRemaining3 L _ k₀ _ c v (.inr ⟨_, _, preserves_pairing_of_additivity ((F.map k₀.subtype).ultrafilterProd l)
      (d2.trans (Nat.le_self_pow hlProp.ne' _)), fun i α => by rw [← map_iterate_component, coeff_map]; exact Subtype.prop _,
      C (w ^ (1 * q.totalDegree)) * bind₁ (HomogeneousSelfMap.ratio_scalar_descends g⁻¹).F (map (algebraMap K L) s), MvPolynomial.funext fun y => by
        obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
        rw [HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, HomogeneousSelfMap.iterate_action, hw, eval_smul_of_isHomogeneous2 u, ev, hPullFactor _ _ _ hInnerSpec,
          map_mul, map_mul, ev, ev, eval_C, mul_left_comm]⟩)
    obtain ⟨G, hG⟩ : ∃ G, map k₀.subtype G = r • bind₁ (HomogeneousSelfMap.ratio_scalar_descends g⁻¹).F (map (algebraMap K L) q) :=
      mem_range_map_iff_coeffs_subset.2 fun x b => (mem_coeffs_iff.1 b).elim fun α e => ⟨⟨_, hr α⟩, e.2.symm⟩
    refine ⟨_, (pre (fun y => aeval y q = 0) ⟨G, (CoordDual.of_homogeneous_ne_zero (IsHomogeneous.of_map k₀.subtype.injective
      (hG ▸ (homogeneousSubmodule _ L _).smul_mem r u)) fun z => smul_ne_zero hLowerPos v.ne_zero (by rw [← hG, z, map_zero])).1,
      fun y => by rw [hG, smul_eval, ev, mul_eq_zero, or_iff_right hLowerPos]⟩ (m + l)).union3 p1,
      fun y => Or.imp ?_ (p2 y), fun y z => ?_⟩
    · rintro ⟨_ | i, b, z⟩
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 hlProp
        exact ⟨l, by omega, (hPullFactor _ _ _ hInnerSpec y).trans (mul_eq_zero_of_left z _)⟩
      · exact ⟨i, by omega, z⟩
    · exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).imp
        (fun z => ⟨m, by omega, (hPullFactor _ _ _ hOuterSpec y).trans (mul_eq_zero_of_left z _)⟩) (hSpec y)

end SupplementaryConditions.T
