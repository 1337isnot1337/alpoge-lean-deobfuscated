/- Reading edition
Shows inclusions of vanishing ideals extend along integral elements via valuation
subrings, and that low-degree vanishing suffices to force inclusion of the full vanishing
ideal.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.F.FiltrationMultipliersAndAlgebraicDependence
set_option autoImplicit false

namespace ValuationHeights3.AlgebraicDependenceBounds
open MvPolynomial Set BoundContext SupplementaryConsequences
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {k L Ω ι σ τ κ : Type} [Field k] [Field L] [Algebra k L] [Field Ω] [Algebra k Ω] {g G : ℕ} {y : τ → L} {w : κ → L}

theorem mem_defectIdeal {u : ι → L} {P} : P ∈ defectIdeal k u ↔ aeval u P = 0 := Iff.rfl
theorem reindex2 {u : ι → L} {z : ι → Ω} (h : defectIdeal k u ≤ defectIdeal k z) (f : σ → ι) {u' z'} (e : ∀ i, u (f i) = u' i) (e' : ∀ i, z (f i) = z' i) :
    defectIdeal k u' ≤ defectIdeal k z' := fun R n => by
  obtain rfl : u ∘ f = u' := funext e
  obtain rfl : z ∘ f = z' := funext e'
  rw [mem_defectIdeal, ← aeval_rename] at n ⊢
  exact h n
theorem sum_product_of_injective_placement [IsAlgClosed Ω] {u : ι → L} {z : ι → Ω} (h : defectIdeal k u ≤ defectIdeal k z) : ∃ (O : ValuationSubring L) (ξ : O →+* Ω),
    (∀ P : MvPolynomial ι k, ∃ m, ξ ⟨aeval u P, m⟩ = aeval z P) ∧ ∀ a : O, ξ a = 0 ↔ O.valuation a < 1 := by
  let f : MvPolynomial ι k →+* L := (aeval u : _ →ₐ[k] L)
  obtain ⟨O, m, ξ, a, b⟩ := exists_valuationSubring_extending_hom f.range (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(aeval z : _ →ₐ[k] Ω).toRingHom, fun P m => h (congrArg Subtype.val m :)⟩)
  exact ⟨O, ξ, fun P => ⟨_, (a (f.rangeRestrict P)).trans (RingHom.liftOfRightInverse_comp_apply _ _ _ _ P)⟩, b⟩
theorem exists_extension_of_integral4 [IsAlgClosed Ω] {u : ι → L} {z : ι → Ω} (h : defectIdeal k u ≤ defectIdeal k z) (i : ∀ l, IsIntegral (Algebra.adjoin k (range u)) (w l)) :
    ∃ x : κ → Ω, defectIdeal k (Sum.elim u w) ≤ defectIdeal k (Sum.elim z x) := by
  obtain ⟨O, ξ, a, -⟩ := sum_product_of_injective_placement h
  choose m a using a
  choose v hWitness using fun l => IsIntegrallyClosed.isIntegral_iff.1 ((i l).map_of_comp_eq
    ((algebraMap (Algebra.adjoin k (range u)) L).codRestrict O fun b => by
    obtain ⟨P, e⟩ := (Algebra.adjoin_range_eq_range_aeval k u).le b.2
    exact (congrArg (· ∈ O) e).mp (m P)) (.id L) rfl)
  have : ∀ P : MvPolynomial (ι ⊕ κ) k, ∃ b : O, b = aeval (Sum.elim u w) P ∧ ξ b = aeval (Sum.elim z (ξ ∘ v)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨⟨_, m (C c)⟩, by simp, (a _).trans (by simp)⟩
    | add p q hp hq => exact let ⟨b, p⟩ := hp; let ⟨c, q⟩ := hq; ⟨b + c, by simp [p.1, q.1], by simp [p.2, q.2]⟩
    | mul_X p j hp =>
      obtain ⟨b, p⟩ := hp
      rcases j with j | j
      exacts [⟨b * ⟨_, m (X j)⟩, by simp [p.1], by rw [map_mul, a]; simp [p.2]⟩, ⟨b * v j, by simp [p.1, show (v j : L) = w j from hWitness j], by simp [p.2]⟩]
  refine ⟨ξ ∘ v, fun P e => ?_⟩
  obtain ⟨b, p, q⟩ := this P
  exact q.symm.trans ((congrArg ξ (show b = 0 from Subtype.ext (p.trans e))).trans ξ.map_zero)
theorem degree_le_of_bounded_shear {u : ι → L} {a : L} (i : IsIntegral (Algebra.adjoin k (range u)) a) :
    ∃ M : MvPolynomial (Option ι) k, (optionEquivLeft k ι M).Monic ∧ aeval (fun o : Option ι => o.elim a u) M = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at i
  obtain ⟨p, m, e⟩ := i
  obtain ⟨q, rfl, -, o⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := ((aeval u).rangeRestrict : _ →ₐ[k] _).toRingHom)
    (Polynomial.map_surjective _ (aeval u).rangeRestrict_surjective p) m
  obtain ⟨M, rfl⟩ := (optionEquivLeft k ι).surjective q
  exact ⟨M, o, (eval_optionEquivLeft_eq_aeval4 a u M).symm.trans ((Polynomial.eval₂_map _ _ _).symm.trans e :)⟩
theorem isIntegral_adjoin_of_mem {s : Set L} {a : L} (h : a ∈ s) : IsIntegral (Algebra.adjoin k s) a :=
  isIntegral_algebraMap (x := (⟨a, Algebra.subset_adjoin h⟩ : Algebra.adjoin k s))
variable [CharZero k]
theorem exists_algebraicIndependent_affineLinear_integral (n : ℕ) : ∀ (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ k), card σ ≤ n → (∀ i, (p i).totalDegree ≤ 1) →
    (∀ l, IsIntegral (Algebra.adjoin k (range fun i => aeval w (p i))) (w l)) → ∃ (σ : Type) (_ : Fintype σ) (p : σ → MvPolynomial κ k),
      card σ ≤ n ∧ (∀ i, (p i).totalDegree ≤ 1) ∧ (∀ l, IsIntegral (Algebra.adjoin k (range fun i => aeval w (p i))) (w l)) ∧
        AlgebraicIndependent k fun i => aeval w (p i) := by
  classical
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro σ _ p c d i
  by_cases a : AlgebraicIndependent k fun i => aeval w (p i)
  · exact ⟨σ, _, p, c, d, i, a⟩
  obtain ⟨j⟩ : Nonempty σ := not_isEmpty_iff.1 fun _ => a algebraicIndependent_empty_type
  obtain ⟨F, e, o⟩ : ∃ F : MvPolynomial σ k, aeval (fun i => aeval w (p i)) F = 0 ∧ F ≠ 0 := by simpa [algebraicIndependent_iff] using a
  obtain ⟨b, q⟩ := exists_eval_ne_zero_infinite_field (k := k) _ (mul_ne_zero (X_ne_zero j) (top_homogeneous_component_ne_zero2 F o))
  rw [map_mul, eval_X, mul_ne_zero_iff] at q
  have l := (Fintype.card_subtype_lt (p := (· ≠ j)) (x := j) (by simp)).trans_le c
  obtain ⟨σ', _, p', c', r⟩ := ih _ l {i // i ≠ j} (fun i => b j • p i - b i • p j) le_rfl (fun i => (totalDegree_sub _ _).trans
    (max_le ((totalDegree_smul_le _ _).trans (d _)) ((totalDegree_smul_le _ _).trans (d _)))) fun l => trdegSet_insert_integral _ _ _ (by
      rintro _ ⟨t, rfl⟩
      exact (congrArg (fun f => IsIntegral (Algebra.adjoin k (range f)) _) (funext fun i => by simp only [map_sub, map_smul])).mpr
        (generic_projection_aux _ j F e b q.1 q.2 t)) (i l)
  exact ⟨σ', _, p', c'.trans l.le, r⟩
theorem rowSchedule : Control (3 * T 0 g) ≤ T 8 g :=
  have x : ∀ {j}, Le (j + 1) (T 0 g) (3 * T 0 g) := .mul .discriminant_estimates_le_bound (.pairSub le_rfl)
  boostedConfig 7 0 (.mul x (.add (.pow (.pow x .discriminant_estimates_le_bound) x) .discriminant_estimates_le_bound))
variable [Fintype σ] [Fintype τ] [Fintype κ] (F : ModPReduction k g y w)
include F
omit [CharZero k] in
theorem exists_integral_dependence_polys : ∃ H : κ → Polynomial (MvPolynomial τ k), ∀ l, (H l).natDegree ≤ 3 * T 0 g ∧ (∀ i, ((H l).coeff i).totalDegree ≤ 3 * T 0 g) ∧
    aeval y (H l).leadingCoeff ≠ 0 ∧ (H l).eval₂ (aeval y : _ →ₐ[k] L) (w l) = 0 := by
  choose P o d e using F.2.2
  replace d := fun l => (d l).trans ((self_le_T 0 g).trans (Nat.le_mul_of_pos_left _ three_pos))
  exact ⟨fun l => optionEquivLeft k τ (P l), fun l => ⟨(natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans (d l)),
    fun i => (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (d l), fun q => o l ((optionEquivLeft k τ).map_eq_zero_iff.1
      (Polynomial.leadingCoeff_eq_zero.1 (algebraicIndependent_iff.1 F.1 _ q))), (eval_optionEquivLeft_eq_aeval4 _ _ _).trans (e l)⟩⟩
theorem dependsOn {p : σ → MvPolynomial κ k} (d : ∀ i, (p i).totalDegree ≤ g + 1) (c : card σ ≤ g + 1)
    (h : ¬ AlgebraicIndependent k fun i => aeval w (p i)) :
    ∃ P : MvPolynomial σ k, P ≠ 0 ∧ P.totalDegree ≤ T 8 g ∧ aeval (fun i => aeval w (p i)) P = 0 := by
  classical
  obtain ⟨H, hH⟩ := exists_integral_dependence_polys F
  obtain ⟨S, i, n⟩ := exists_indep_subset_of_not_indep F.1 h
  have := F.2.1
  have := self_le_T 0 g
  have : 65536 ≤ T 0 g := large_T 0 g
  have : card S ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := alg_closed_points_very_dense H hH (Sum.elim (fun t : S => X (.inl t)) fun i => rename .inr (p i)) (by
    rintro (t | i)
    exacts [(totalDegree_X _).trans_le (by omega), (totalDegree_rename_le _ _).trans ((d i).trans (by omega))]) (by omega) (by omega)
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨v, q⟩ := exists_eval_ne_zero_infinite_field (k := k) μ o
  refine ⟨aeval (Sum.elim (fun t => C (v (.inl t))) X) μ, fun z => q ?_, (totalDegree_aeval_le_mul3 (e := 1) (by rintro (t | i) <;> simp) μ).trans
    ((mul_one _).trans_le (b.trans rowSchedule)), ?_⟩
  · have := congrArg (aeval fun i => v (.inr i)) z
    rw [comp_aeval_apply, map_zero] at this
    exact (congrArg (aeval · μ) (funext (by rintro (t | i) <;> simp))).trans this
  have a : ∀ x : S → L, aeval x (aeval (Sum.elim X fun i => C (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin k (range fun i => aeval w (p i)))) μ) = aeval (Sum.elim x fun i => aeval w (p i)) μ := fun x =>
    (comp_aeval_apply _ ((aeval x).restrictScalars k) μ).trans (congrArg (aeval · μ) (funext (by rintro (t | i) <;> simp)))
  have := a fun t => algebraMap k L (v (.inl t))
  rw [algebraicIndependent_iff.1 i _ ((a _).trans ((congrArg (aeval · μ) (funext (by rintro (t | i) <;> simp [aeval_rename]))).trans e)),
    map_zero] at this
  rw [comp_aeval_apply, this]
  exact congrArg (aeval · μ) (funext (by rintro (t | i) <;> simp))
omit F

theorem curve_valuation_ratio_cases : AlgebraicDependenceBound4 := by
  intro k L τ κ _ _ _ _ _ _ g y w F
  have := F.2.1
  refine ⟨fun P a n d o e => ?_, fun h => by simpa using dependsOn F (p := X) (by simp) (by omega) (by simpa using h)⟩
  obtain ⟨H, hH⟩ := exists_integral_dependence_polys F
  have := self_le_T 0 g
  have : 65536 ≤ T 0 g := large_T 0 g
  have c : ∀ {ι} (x : ι → L) (q : MvPolynomial ι k), aeval (Polynomial.C ∘ x) q = Polynomial.C (aeval x q) := fun x q =>
    (comp_aeval_apply x Polynomial.CAlgHom q).symm
  have c' : ∀ q : MvPolynomial τ k, aeval (fun o : Option τ => o.elim Polynomial.X (Polynomial.C ∘ y)) (rename some q) =
    Polynomial.C (aeval y q) := fun q => (aeval_rename _ _ _).trans (c y q)
  obtain ⟨μ, m, b, r⟩ := alg_closed_points_very_dense (y := fun o : Option τ => o.elim Polynomial.X (Polynomial.C ∘ y)) (w := Polynomial.C ∘ w) (G := 3 * T 0 g)
    (fun l => (H l).map (rename some).toRingHom) (fun l => ⟨Polynomial.natDegree_map_le.trans (hH l).1,
      fun i => by rw [Polynomial.coeff_map]; exact (totalDegree_rename_le _ _).trans ((hH l).2.1 i),
      by rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Option.some_injective τ))]
         exact (c' _).trans_ne (Polynomial.C_ne_zero.2 (hH l).2.2.1),
      by rw [Polynomial.eval₂_map, ← Polynomial.C_0, ← (hH l).2.2.2, Polynomial.hom_eval₂]
         exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext c')⟩)
    (fun o : Option (Option τ) => o.elim (∑ i ∈ Finset.range (g + 1), rename .inr (P.coeff i) * X (.inl none) ^ i) fun o => X (.inl o)) (by
      rintro (_ | t)
      · refine totalDegree_finsetSum_le fun i m => (totalDegree_mul _ _).trans ?_
        have := (totalDegree_rename_le (Sum.inr : _ → Option τ ⊕ κ) _).trans (d i)
        have := Finset.mem_range.1 m
        rw [totalDegree_X_pow]; omega
      · exact (totalDegree_X _).trans_le (by omega)) (by omega) (by rw [Fintype.card_option]; omega) (by simp)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨j, p, q⟩ := low (t := fun o : Option τ => o.elim Polynomial.X (Polynomial.C ∘ y)) m o ((congrArg (aeval · μ) (funext (by
    rintro (_ | t)
    · refine (Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans n))).trans ?_
      simp [aeval_rename, c]
    · simp))).trans r)
  refine ⟨_, p, (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (b.trans rowSchedule), ?_⟩
  replace q := map_dvd ((Polynomial.aeval a).restrictScalars k) q
  rw [comp_aeval_apply, show (Polynomial.aeval a).restrictScalars k (P.map (aeval w).toRingHom) = 0 from (Polynomial.eval_map _ _).trans e,
    zero_dvd_iff] at q
  exact (congrArg (aeval · _) (funext (by rintro (_ | t) <;> simp))).trans q
theorem defectIdeal_le_of_linear_coords (F : ModPReduction k g y w) {z : κ → Ω} (h : ∀ P ∈ defectIdeal k w, P.totalDegree ≤ T 8 g → aeval z P = 0) {q : Option σ → MvPolynomial κ k}
    (d : ∀ o, (q o).totalDegree ≤ 1) (c : card σ ≤ g) (a : AlgebraicIndependent k fun i => aeval w (q (some i)))
    (i : IsIntegral (Algebra.adjoin k (range fun i => aeval w (q (some i)))) (aeval w (q none))) :
    defectIdeal k (fun o => aeval w (q o)) ≤ defectIdeal k fun o => aeval z (q o) := fun R n => by
  have hAevalOption : (fun o => aeval w (q o)) = fun o => o.elim (aeval w (q none)) fun i => aeval w (q (some i)) := funext (by rintro (_ | _) <;> rfl)
  obtain ⟨μ, o, b, r⟩ := dependsOn F (fun o => (d o).trans (by omega)) (by rw [Fintype.card_option]; omega) fun n => by
    rw [hAevalOption, AlgebraicIndependent.option_iff] at n
    exact n.2 i.isAlgebraic
  obtain ⟨W, pr, hWDeg, r⟩ := paired_common_condition_proof o r
  have s := h (aeval q W) (mem_defectIdeal.2 (by rw [comp_aeval_apply, r])) ((totalDegree_aeval_le_mul3 d W).trans ((mul_one _).trans_le
    ((totalDegree_le_of_dvd_of_isDomain hWDeg o).trans b)))
  rw [mem_defectIdeal, hAevalOption] at n
  rw [hAevalOption] at r
  obtain ⟨U, rfl⟩ := coordWeight a pr r n
  rw [mem_defectIdeal, map_mul, ← comp_aeval_apply, s, zero_mul]
theorem defectIdeal_le_of_low_degree_vanishing [IsAlgClosed Ω] (F : ModPReduction k g y w) {z : κ → Ω} (h : ∀ P ∈ defectIdeal k w, P.totalDegree ≤ T 8 g → aeval z P = 0) : defectIdeal k w ≤ defectIdeal k z := by
  classical
  obtain ⟨σ, _, p, c, d, i, a⟩ := exists_algebraicIndependent_affineLinear_integral (w := w) _ κ X le_rfl (by simp) fun l => isIntegral_adjoin_of_mem (k := k) ⟨l, aeval_X _ _⟩
  choose M m e using fun l => degree_le_of_bounded_shear (i l)
  obtain ⟨Z, hFiniteSols⟩ : ∃ Z : Finset (κ → Ω), ∀ x : κ → Ω, (∀ l, aeval (fun o : Option σ => o.elim (x l) fun i => aeval z (p i)) (M l) = 0) → x ∈ Z :=
    ⟨Fintype.piFinset fun l => ((optionEquivLeft k σ (M l)).map (aeval fun i => aeval z (p i) : _ →ₐ[k] Ω)).roots.toFinset, fun x o =>
      Fintype.mem_piFinset.2 fun l => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots ((m l).map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, eval_optionEquivLeft_eq_aeval4, o]⟩
  obtain ⟨t, q⟩ := exists_eval_ne_zero_infinite_field (k := k) (∏ x ∈ Z.erase z, ∑ l, C (x l - z l) * X l) (Finset.prod_ne_zero_iff.2 fun x o r =>
    Finset.ne_of_mem_erase o (funext fun l => by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single l 1)) r))
  obtain ⟨θ, d', hThetaEq⟩ : ∃ θ : MvPolynomial κ k, θ.totalDegree ≤ 1 ∧ θ = ∑ l, t l • X l :=
    ⟨_, totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (totalDegree_X _).le, rfl⟩
  obtain ⟨x, hx⟩ := exists_extension_of_integral4 (w := w) (defectIdeal_le_of_linear_coords F h (q := fun o => o.elim θ p) (by rintro (_ | _); exacts [d', d _]) (by have := F.2.1; omega) a (by
    rw [Option.elim_none, hThetaEq, map_sum]
    exact IsIntegral.sum _ fun l _ => by rw [map_smul, aeval_X]; exact (i l).smul (t l))) fun l =>
      trdegSet_insert_integral _ _ _ (by rintro _ ⟨j, e⟩; exact isIntegral_adjoin_of_mem ⟨some j, e⟩) (i l)
  obtain rfl : x = z := by
    by_contra n
    rw [map_prod] at q
    refine q (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, hFiniteSols x fun l => reindex2 hx (fun o => o.elim (.inr l) (.inl ∘ some)) ?_ ?_ (e l)⟩) ?_)
    iterate 2 rintro (_ | _) <;> rfl
    have := mem_defectIdeal.1 (@hx (rename .inr θ - X (.inl none)) (mem_defectIdeal.2 (by simp [aeval_rename])))
    simpa [aeval_rename, hThetaEq, mul_sub, Algebra.smul_def, mul_comm] using this
  exact reindex2 hx .inr (fun _ => rfl) fun _ => rfl
theorem cut2 : EquationHeightBound := fun k _ _ _ _ _ _ _ _ _ _ _ _ F Ω _ _ z h R n => (algebraMap Ω (AlgebraicClosure Ω)).injective
  (((comp_aeval_apply z (IsScalarTower.toAlgHom k Ω _) R).trans (defectIdeal_le_of_low_degree_vanishing F (fun P m d => (comp_aeval_apply z (IsScalarTower.toAlgHom k Ω _) P).symm.trans
    (by rw [h P m (le_T_of_le_T d), map_zero])) n)).trans (map_zero _).symm)
theorem hPrimeCase : NullstellensatzBound := by
  classical
  intro k L τ κ _ _ _ _ _ _ g y w F S h
  obtain ⟨s, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial κ k) {P ∈ defectIdeal k w | P.totalDegree ≤ T 8 g}).1
    (IsNoetherian.noetherian _)
  obtain ⟨Q, d, e⟩ := open ArithmeticCore ArithmeticCore.V in PointBounds2.nullstellensatz_effective_holds k κ (κ ⊕ s) (T 8 g) (Sum.elim (fun l => if l ∈ S then X l else 0) (·.1)) (by
    rintro (l | P)
    · rw [Sum.elim_inl]
      split_ifs
      exacts [(totalDegree_X _).trans_le (le_trans (by decide) (large_T 8 g)), Nat.zero_le _]
    · exact (a P.2).2) fun z => by
      by_contra! n
      obtain ⟨O, ξ, p, q⟩ := sum_product_of_injective_placement (defectIdeal_le_of_low_degree_vanishing F fun P m d => (Submodule.span_le (p := defectIdeal k z)).2 (fun P m => n (.inr ⟨P, m⟩))
        (b.le (Submodule.subset_span ⟨m, d⟩)))
      obtain ⟨l, m, o⟩ := h O (fun c => by simpa using (p (C c)).1) fun l => by simpa using (p (X l)).1
      simpa [o] using (q _).1 ((p (X l)).2.trans (by simpa [m] using n (.inl l)))
  refine ⟨fun l => Q (.inl l), fun l => (d _).trans ?_, ?_⟩
  · unfold ArithmeticCore.HeightGrowth.bezoutDegreeBound
    have : card κ ≤ T 8 g := le_tower3 8 (by have := F.2.1; omega)
    refine boostedConfig 22 8 ?_
    repeat' first | exact Le.pairSub (by with_reducible first | assumption | rfl) | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · have := congrArg (aeval w) e
    rw [map_sum, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset s)) fun P _ => by
      rw [map_mul, show aeval w (Sum.elim _ _ (.inr P)) = 0 from (a P.2).1, mul_zero]] at this
    simpa [apply_ite (aeval w), mul_comm] using this
end ValuationHeights3.AlgebraicDependenceBounds
