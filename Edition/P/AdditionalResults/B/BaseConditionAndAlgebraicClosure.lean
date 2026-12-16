/- Reading edition
Relates coordinate ratio sets to algebraic closures under algebra maps, shows
transcendental ratios block the universal base condition, and builds algebraically closed
lifts for self-maps.
-/

import P.AdditionalResults.W.WeightedFormsAndSpecialization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.LocalDivisibility2
open MvPolynomial IntermediateField ArithmeticBackground Matrix SupplementaryConditions.TraceForms SupplementaryConditions.W
open BoundContext (embed2 translateWitt defectIdeal)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 ConjugateDefinedOver Lift SpecializationProperty LiftDescentStatement IterateDescentStatement)
noncomputable section
variable {κ Ω W L σ : Type} [Field κ] [Field Ω] [Field W] [Field L] [Algebra κ Ω] [Algebra κ W] [Algebra κ L]

theorem exists_relation_set_of_conjugate [IsAlgClosed κ] [CharZero κ] [Algebra Ω W] [IsScalarTower κ Ω W] {f : HomogeneousSelfMap κ 2} {l m : ℕ} {ι : Fin 3 → ArithmeticCompatibleForms Ω 1}
    (hm : ∀ i, (ι i).IsHomogeneous m) (m0 : 0 < m) {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ point2 ι w = (f.pow l).map_mem2 (point2 ι w)) {ψ : HomogeneousSelfMap κ 1} {c : W} (hψ : ψ.map_mem2 w = c • Ψ ∘ w) (hlPos12 : 0 < l) (d2 : 2 ≤ ψ.d)
    (base : ∀ y : Fin 3 → κ, Base (point2 ι w) (w 0 / w 1) ((f.pow l).map_mem2 y) → Base (point2 ι w) (w 0 / w 1) y) :
    ∃ R, SemiconjugacySystem f l ψ R ∧ (∀ s : Fin 2 → Ω, SystemVanishes R (point2 ι s) s) ∧ ∀ y : Fin 3 → κ, (∀ s, SystemVanishes R y s) → Base (point2 ι w) (w 0 / w 1) y := by
  obtain ⟨R, r1, r2⟩ := exists_finite_relation_set (κ := κ) (point2 ι w) w
  have hwOneNeZero := hw.ne_zero 1
  have sp : ∀ P : MvPolynomial PointParamIndex κ, aeval (Sum.elim (point2 ι w) w) P = 0 → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L]
      [IsScalarTower κ Ω L] (s : Fin 2 → L), aeval (Sum.elim (point2 ι s) s) P = 0 := fun P h => by
    have e : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L] [IsScalarTower κ Ω L] (s : Fin 2 → L),
        aeval s (aeval (Sum.elim ι X) P : ArithmeticCompatibleForms Ω 1) = aeval (Sum.elim (point2 ι s) s) P := fun L _ _ _ _ s =>
      (comp_aeval_apply _ ((aeval s : ArithmeticCompatibleForms Ω 1 →ₐ[Ω] L).restrictScalars κ) P).trans (congrArg (aeval · P)
        (_root_.funext fun o => by cases o; exacts [rfl, aeval_X _ _]))
    intro L _ _ _ _ s
    rw [← e, hw.eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have al : ∀ (P : MvPolynomial PointParamIndex κ) (y : Fin 3 → κ), (∀ s : Fin 2 → κ, aeval (Sum.elim y s) P = 0) ↔
      aeval (Sum.elim (fun i => algebraMap κ W (y i)) w) P = 0 := fun P y => by
    have e : ∀ (L : Type) [Field L] [Algebra κ L] (s : Fin 2 → L), aeval s (aeval (Sum.elim (fun i => C (y i)) X) P :
        MvPolynomial (Fin 2) κ) = aeval (Sum.elim (fun i => algebraMap κ L (y i)) s) P := fun L _ _ s =>
      (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o; exacts [aeval_C _ _, aeval_X _ _]))
    refine ⟨fun h => ?_, fun h s => (e κ s).symm.trans ?_⟩
    · rw [← e, eq_zero_of_eval_comp_eq_zero (RingHom.id κ) fun s => (e κ s).trans (h s), map_zero]
    · rw [(hw.restrictScalars (algebraMap κ Ω).injective).eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have hToBase : ∀ y : Fin 3 → κ, (∀ s, SystemVanishes R y s) → Base (point2 ι w) (w 0 / w 1) y := fun y h P hP => by
    obtain ⟨P', p⟩ := exists_clear_denominators_poly2 (Ω := κ) (σ := PointParamIndex) (fun o : Option (Fin 3) => o.elim (X (.inr 0)) fun i => X (.inl i))
      (fun o => o.elim (X (.inr 1)) fun _ => 1) P
    have p' : ∀ (y : Fin 3 → W) (b : W), b ≠ 0 → (aeval (Sum.elim y (b • w)) P' = 0 ↔
        aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y) P = 0) := fun y b z =>
      (p W _ fun o => by cases o <;> simp [z, hwOneNeZero]).trans (Eq.congr_left (congrArg (aeval · P)
        (_root_.funext fun o => by cases o <;> simp [mul_div_mul_left _ _ z])))
    have p1 := fun y => p' y 1 one_ne_zero
    simp only [one_smul] at p1
    refine (p1 _).1 ((al P' y).1 fun s => r2 P' (fun a b => ?_) y s (h s))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : κ) m0
    have := sp P' ((p1 _).2 hP) W (algebraMap κ W c • w)
    rw [show point2 ι (algebraMap κ W c • w) = algebraMap κ W c ^ m • point2 ι w from _root_.funext fun i => aeval_smul_of_is_homogeneous (hm i) _ _,
      ← map_pow, hc] at this
    exact (p' _ _ ((_root_.map_ne_zero _).2 b.ne_zero)).2 ((p' _ _ ((_root_.map_ne_zero _).2 fun z => a.ne_zero (by
      rw [← hc, z, zero_pow m0.ne']))).1 this)
  have hFromBase : ∀ y : Fin 3 → κ, Base (point2 ι w) (w 0 / w 1) y → ∀ s, SystemVanishes R y s := fun y h s P hP => by
    obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
    have k : ∀ y : Fin 3 → W, aeval (Sum.elim y w) P = w 1 ^ e.2 * aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y)
        (aeval (Sum.elim (fun i => X (some i)) ![X none, 1]) P : MvPolynomial (Option (Fin 3)) κ) := fun y => by
      have := aeval_smul_weighted he 1 (w 1) y ![w 0 / w 1, 1]
      rw [one_smul, one_pow, one_mul, show w 1 • ![w 0 / w 1, 1] = w from _root_.funext (Fin.forall_fin_two.2
        ⟨mul_div_cancel₀ _ hwOneNeZero, mul_one _⟩)] at this
      rw [this, comp_aeval_apply]
      exact congrArg (fun z => _ * aeval z P) (_root_.funext (Sum.forall.2 ⟨fun i => by simp,
        Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩))
    refine (al P y).2 ?_ s
    rw [k, h _ ((mul_eq_zero.1 ((k _).symm.trans h0)).resolve_left (pow_ne_zero _ hwOneNeZero)), mul_zero]
  refine ⟨R, ⟨⟨hlPos12, d2⟩, fun P h => (r1 P h).1, fun y s z P hP => ?_, fun y h => hFromBase y (base y (hToBase _ h))⟩,
    fun s P hP => sp P (r1 P hP).2 Ω s, hToBase⟩
  obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
  have k : ∀ (L : Type) [Field L] [Algebra κ L] (y : Fin 3 → L) (s : Fin 2 → L), aeval (Sum.elim y s) (aeval (Sum.elim
      (fun i => rename .inl ((f.pow l).F i)) fun i => rename .inr (ψ.F i)) P : MvPolynomial PointParamIndex κ) =
      aeval (Sum.elim ((f.pow l).map_mem2 y) (ψ.map_mem2 s)) P := fun L _ _ y s =>
    (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> exact aeval_rename _ _ _))
  refine (k κ y s).symm.trans (r2 _ (fun a b => ?_) y s z)
  rw [k, HomogeneousSelfMap.eval_smul2, HomogeneousSelfMap.eval_smul2, ← hx, hψ, smul_smul, aeval_smul_weighted he, ← Sum.comp_elim]
  exact mul_eq_zero_of_right _ ((comp_aeval_apply _ Ψ P).symm.trans ((congrArg Ψ h0).trans (map_zero Ψ)))

theorem not_all_base_of_transcendental [Infinite κ] {x : Fin 3 → W} {u : W} (t : Transcendental κ u) (a : u ∈ algClosureSet κ (Set.range x)) :
    ¬ ∀ y : Fin 3 → κ, Base x u y := fun h =>
  (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun P hP => eq_zero_of_eval_comp_eq_zero (RingHom.id κ) fun z => by
    obtain ⟨p, hp⟩ := exists_univariate_specialization P (z ∘ some)
    obtain rfl := transcendental_iff.1 t p ((hp W u).trans (h _ P hP))
    exact Eq.trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl)) ((hp κ (z none)).symm.trans (map_zero _)))).2
    (isAlgebraic_adjoin_iff.1 (mem_closure_iff_is_algebraic_adjoin.1 a))

theorem base_comp_iff (j : L →ₐ[κ] W) {x : Fin 3 → L} {u : L} {y : Fin 3 → κ} : Base (j ∘ x) (j u) y ↔ Base x u y := by
  have e : ∀ (x : Fin 3 → L) (P : MvPolynomial (Option (Fin 3)) κ), aeval (fun o : Option (Fin 3) => o.elim (j u) fun i => j (x i)) P
      = 0 ↔ aeval (fun o : Option (Fin 3) => o.elim u x) P = 0 := fun x P => (Eq.congr_left ((comp_aeval_apply _ j P).trans
    (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl))).symm).trans (map_eq_zero j)
  refine forall_congr' fun P => imp_congr (e x P) ?_
  rw [← e]
  simp only [AlgHom.commutes]

theorem specializable_of_comp (j : L →ₐ[κ] W) {kt : Subfield κ} {v : σ → L} (h : SpecializationProperty kt fun i => j (v i)) : SpecializationProperty kt v := fun P Q a b =>
  h P Q ((comp_aeval_apply _ j P).symm.trans ((map_eq_zero j).2 a))
    ((comp_aeval_apply _ j Q).symm.trans_ne ((_root_.map_ne_zero j).2 b))

theorem map_mem_valClosure_iff (j : L →ₐ[κ] W) {s : Set L} {a : L} : j a ∈ algClosureSet κ (j '' s) ↔ a ∈ algClosureSet κ s := by
  rw [mem_closure_iff_is_algebraic_adjoin, mem_closure_iff_is_algebraic_adjoin, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ j) j j.injective (by ext; rfl)

theorem image_ratioSet (j : L →ₐ[κ] W) (x : σ → L) : j '' embed2 x = embed2 (j ∘ x) := Set.ext fun _ =>
  ⟨fun ⟨_, ⟨i, k, e⟩, h⟩ => ⟨i, k, h.symm.trans (e ▸ map_div₀ j _ _)⟩, fun ⟨i, k, e⟩ => ⟨_, ⟨i, k, rfl⟩, e ▸ map_div₀ j _ _⟩⟩

theorem aeval_mem {K : IntermediateField κ W} {y : σ → W} (h : ∀ i, y i ∈ K) (P : MvPolynomial σ κ) : aeval y P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact K.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h i)

theorem eq_smul_normalize {x : Fin 3 → W} (h : x 0 ≠ 0) : x = x 0 • fun i => x i / x 0 :=
  _root_.funext fun _ => (mul_div_cancel₀ _ h).symm

theorem ratioSet_image_subset_closure (G : HomogeneousSelfMap κ 2) {x : Fin 3 → W} (h : x 0 ≠ 0) : embed2 (G.map_mem2 x) ⊆ algClosureSet κ (embed2 x) := by
  rintro _ ⟨i, j, rfl⟩
  have m := aeval_mem fun i => subset_adjoin κ (embed2 x) ⟨i, 0, rfl⟩
  rw [(congrArg G.map_mem2 (eq_smul_normalize h)).trans (G.eval_smul2 _ _)]
  exact mem_closure_of_mem_adjoin6 (Set.mem_of_eq_of_mem (mul_div_mul_left _ _ (pow_ne_zero _ h)) (div_mem (m _) (m _)))

theorem ratioSet_subset_closure (x : σ → W) : embed2 x ⊆ algClosureSet κ (Set.range x) := fun _ ⟨i, j, e⟩ =>
  e ▸ mem_closure_of_mem_adjoin6 (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

theorem exists_algClosed_lift [IsAlgClosed W] (G : HomogeneousSelfMap κ 2) {x : Fin 3 → W} (ind : AlgebraicIndependent κ x) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ x = G.map_mem2 x) : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra κ L) (j : L →ₐ[κ] W)
      (x' : Fin 3 → L) (φ : L →ₐ[κ] L), j ∘ x' = x ∧ Lift G.F x' φ ∧ (∀ a, j (φ a) = Ψ (j a)) ∧
        algClosureSet κ (Set.range x) ⊆ Set.range j := by
  obtain ⟨L, c, hL⟩ : ∃ L : IntermediateField κ W, IsAlgClosed L ∧ ∀ a, a ∈ L ↔ a ∈ algClosureSet κ (Set.range x) :=
    ⟨(algebraicClosure (adjoin κ (Set.range x)) W).restrictScalars κ,
      (algebraicClosure.isAlgClosure (adjoin κ (Set.range x)) W).isAlgClosed, fun _ => mem_algebraicClosure_iff.trans mem_closure_iff_is_algebraic_adjoin.symm⟩
  obtain ⟨x, rfl⟩ : ∃ x' : Fin 3 → L, L.val ∘ x' = x := ⟨fun i => ⟨x i, (hL _).2 (subset_closure3 _ ⟨i, rfl⟩)⟩, rfl⟩
  refine ⟨L, _, c, _, L.val, x, (Ψ.comp L.val).codRestrict L.toSubalgebra fun a => (hL _).2 (closure_subset_closure_of_subset2 ?_
    ((map_mem_valClosure_iff Ψ).2 ((hL _).1 a.2))), rfl, ⟨ind.of_comp _, fun a => mem_closure_iff_is_algebraic_adjoin.1 ((map_mem_valClosure_iff L.val).1 ?_), fun i => Subtype.ext
      ((congrFun hx i).trans (comp_aeval_apply _ L.val _).symm)⟩, fun _ => rfl, fun a h => ⟨⟨a, (hL a).2 h⟩, rfl⟩⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_closure_of_mem_adjoin6 (Set.mem_of_eq_of_mem (congrFun hx i) (aeval_mem (fun i => subset_adjoin _ _ (Set.mem_range_self i)) _))
  · rw [← Set.range_comp]
    exact (hL _).1 a.2

variable [IsAlgClosed Ω] {k₀ : Subfield Ω}

theorem isAlgClosed_of_relAlgClosed (h : IsRelAlgClosed2 k₀) : IsAlgClosed k₀ := .of_exists_root _ fun p m i => by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (Polynomial.degree_pos_of_irreducible i).ne'
  exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ Ω).injective
    ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩

omit [IsAlgClosed Ω] in
theorem exists_descent_of_coeffs_mem2 [IsAlgClosed k₀] (Φ : HomogeneousSelfMap Ω 1) (h : ∀ i, Support2 k₀ (Φ.F i)) : ∃ Φ', Φ = baseChangeSelfMap k₀.subtype Φ' := by
  choose G hG using fun i => (mem_range_map_iff_coeffs_subset (f := k₀.subtype) (x := Φ.F i)).2 fun c m =>
    let ⟨α, _, y⟩ := mem_coeffs_iff.1 m; ⟨⟨_, h i α⟩, y.symm⟩
  exact ⟨⟨G, Φ.d, Φ.d_pos, fun i => .of_map k₀.subtype.injective (hG i ▸ Φ.hom i), fun s e => _root_.funext fun j =>
    Subtype.ext (congrFun (Φ.hSolutions (k₀.subtype ∘ s) fun i => by rw [← hG, eval_map_comp4, e, map_zero]) j)⟩,
    HomogeneousSelfMap.ext3 (_root_.funext fun i => (hG i).symm) rfl⟩

theorem transcendental_ratio [Algebra Ω W] {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) : Transcendental Ω (w 0 / w 1) := fun h => by
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible h.isIntegral))
  have := congrArg (eval ![1, 0]) (hw.eq_zero_of_aeval_eq_zero (X 0 - C r * X 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, hr, div_mul_cancel₀ _ (hw.ne_zero 1), sub_self]))
  simp at this

end
end SupplementaryConditions.LocalDivisibility2
