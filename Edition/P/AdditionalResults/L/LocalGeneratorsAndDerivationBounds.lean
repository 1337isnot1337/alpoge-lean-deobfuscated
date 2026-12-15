/- Reading edition
Constructs finite generators for local fraction representations at places where a
separating parameter is integral and uses them to bound valuations of derivatives.
-/

module
public import P.AdditionalResults.F.FunctionFieldPlacesAndResidues

@[expose] public section

open Module IntermediateField Polynomial
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

set_option linter.unusedSectionVars false
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F] {t : F}

theorem exists_separable_ratfunc_tower (h : Transcendental k t) (hs : Algebra.IsSeparable k⟮t⟯ F) : ∃ (_ : Algebra k[X] F) (_ : Algebra (RatFunc k) F)
    (_ : IsScalarTower k k[X] F) (_ : IsScalarTower k[X] (RatFunc k) F),
    FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F ∧ ∀ q, algebraMap k[X] F q = aeval t q := by
  let e := RatFunc.algEquivOfTranscendental t h
  let _ : Algebra (RatFunc k) k⟮t⟯ := e.toRingEquiv.toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮t⟯ F).comp e.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra k[X] F := (aeval t : k[X] →ₐ[k] F).toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) k⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (RatFunc k) k⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) e.surjective
  have := finite_dimensional_over_parameter h
  have : Algebra.IsSeparable (RatFunc k) k⟮t⟯ := ⟨fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    exact isSeparable_algebraMap y⟩
  refine ⟨inferInstance, inferInstance, IsScalarTower.of_algebraMap_eq fun a => (aeval_C t a).symm,
    IsScalarTower.of_algebraMap_eq fun q => ?_, Module.Finite.trans k⟮t⟯ F,
    Algebra.IsSeparable.trans _ k⟮t⟯ F, fun _ => rfl⟩
  change aeval t q = algebraMap k⟮t⟯ F (e (algebraMap _ _ q))
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algebraMap_apply]
  rfl

theorem valuation_constant_le_one2 (P : Place2 k F) (a : k) : P.1 (algebraMap k F a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (P.2.2 a h).le

theorem valuation_aeval_le_one6 (P : Place2 k F) (h : P.1 t ≤ 1) (q : k[X]) : P.1 (aeval t q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_constant_le_one2 P _) (pow_le_one' h _)

theorem valuation_uniformizer_lt_one (P : Place2 k F) : P.1 P.u < 1 := by
  rw [P.uniformizer_spec.1, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem uniformizer_ne_zero (P : Place2 k F) : P.u ≠ 0 := P.uniformizer_spec.2.2

theorem val_div_uniformizer_le_one (P : Place2 k F) {f : F} (h : P.1 f < 1) : P.1 (f / P.u) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (P.uniformizer_spec.1 ▸ WithZero.exp_pos), P.uniformizer_spec.1,
    ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using h

theorem exists_finite_local_generators (h : Transcendental k t) (hs : Algebra.IsSeparable k⟮t⟯ F) : ∃ s : Finset F, ∀ P : Place2 k F, P.1 t ≤ 1 → (∀ g ∈ s, P.1 g ≤ 1) ∧
    ∀ f, P.1 f ≤ 1 → ∃ c c' : F → k[X], P.1 (∑ g ∈ s, aeval t (c' g) * g) = 1 ∧
      f * ∑ g ∈ s, aeval t (c' g) * g = ∑ g ∈ s, aeval t (c g) * g := by
  classical
  obtain ⟨_, _, _, _, _, _, e⟩ := exists_separable_ratfunc_tower h hs
  let B := integralClosure k[X] F
  have : IsFractionRing B F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain k[X] (RatFunc k) F B
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite k[X] (RatFunc k) F B).fg_top
  refine ⟨s.image (↑), fun P hP => ?_⟩
  have hLeOne : ∀ b : B, P.1 b ≤ 1 := fun b => by
    let φ : k[X] →+* P.1.integer := (algebraMap k[X] F).codRestrict _ fun q => e q ▸ valuation_aeval_le_one6 P hP q
    exact (Valuation.integer.integers P.1).mem_of_integral
      (IsIntegral.map_of_comp_eq φ (RingHom.id F) rfl b.2)
  have hRep : ∀ b : B, ∃ c : F → k[X], (b : F) = ∑ g ∈ s.image (↑), aeval t (c g) * g := fun b => by
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (hs.ge (Submodule.mem_top (x := b)))
    refine ⟨fun g => if d : g ∈ B then c ⟨g, d⟩ else 0, ?_⟩
    rw [Finset.sum_image Subtype.val_injective.injOn, ← hc, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun g _ => by
      dsimp only
      rw [dif_pos g.2, ← e, ← Algebra.smul_def]
      rfl
  refine ⟨fun g hg => ?_, fun f hf => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hg
    exact hLeOne b
  let I : Ideal B :=
    { carrier := {b | P.1 b < 1}
      zero_mem' := by simp
      add_mem' := P.1.map_add_lt
      smul_mem' := fun c b hb => (map_mul P.1 (c : F) b).trans_lt
        ((mul_le_of_le_one_left' (hLeOne c)).trans_lt hb) }
  have hEqOne : ∀ b : B, b ∉ I → P.1 b = 1 := fun b hb => (hLeOne b).antisymm (not_lt.1 hb)
  have hPrime : I.IsPrime := ⟨fun d => by simpa [I] using (Ideal.eq_top_iff_one I).1 d, fun {a b} hab =>
    or_iff_not_imp_left.2 fun ha => by
      have : P.1 ((a : F) * b) < 1 := hab
      rwa [map_mul, hEqOne a ha, one_mul] at this⟩
  have hNeBot : I ≠ ⊥ := fun d => by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := B) P.u
    have hbNe := nonZeroDivisors.ne_zero hb
    have a0 : a ≠ 0 := fun z => uniformizer_ne_zero P (by simp [← hab, z])
    refine (valuation_uniformizer_lt_one P).ne ?_
    rw [← hab, map_div₀]
    exact div_eq_one_iff_eq (by simpa using hbNe) |>.2
      ((hEqOne a (by simpa [d] using a0)).trans (hEqOne b (by simpa [d] using hbNe)).symm)
  obtain ⟨b, b', h1, h2⟩ : ∃ b b' : B, P.1 b' = 1 ∧ f * b' = b := by
    obtain ⟨n, d, z | z⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
      (⟨I, hPrime, hNeBot⟩ : IsDedekindDomain.HeightOneSpectrum B) f
    · exact ⟨n, d, hEqOne _ d.2, z⟩
    · refine ⟨d, n, (hLeOne n).antisymm ?_, z⟩
      have := (congrArg P.1 z).trans (hEqOne _ d.2)
      rw [map_mul] at this
      exact this.ge.trans (mul_le_of_le_one_left' hf)
  obtain ⟨c, hc⟩ := hRep b
  obtain ⟨c', hc'⟩ := hRep b'
  exact ⟨c, c', hc' ▸ h1, hc' ▸ hc ▸ h2⟩

theorem val_deriv_le_of_generator_bounds (D : Derivation k F F) (P : Place2 k F) (hP : P.1 t ≤ 1) {s : Finset F}
    (h1 : ∀ g ∈ s, P.1 g ≤ 1) {γ : ℤᵐ⁰} (h2 : P.1 (D t) ≤ γ) (h3 : ∀ g ∈ s, P.1 (D g) ≤ γ) {f : F}
    (hf : P.1 f ≤ 1) (h4 : ∃ c c' : F → k[X], P.1 (∑ g ∈ s, aeval t (c' g) * g) = 1 ∧
      f * ∑ g ∈ s, aeval t (c' g) * g = ∑ g ∈ s, aeval t (c g) * g) : P.1 (D f) ≤ γ := by
  have key : ∀ c : F → k[X], P.1 (D (∑ g ∈ s, aeval t (c g) * g)) ≤ γ := fun c => by
    rw [map_sum]
    refine P.1.map_sum_le fun g hg => ?_
    rw [D.leibniz, D.comp_aeval_eq]
    simp only [smul_eq_mul]
    refine P.1.map_add_le ?_ ?_ <;> simp only [map_mul]
    · exact (mul_le_of_le_one_left' (valuation_aeval_le_one6 P hP _)).trans (h3 g hg)
    · exact (mul_le_of_le_one_left' (h1 g hg)).trans
        ((mul_le_of_le_one_left' (valuation_aeval_le_one6 P hP _)).trans h2)
  obtain ⟨c, c', a, b⟩ := h4
  have e := congrArg D b
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, ← eq_sub_iff_add_eq'] at e
  have e' := congrArg P.1 e
  rw [map_mul, a, one_mul] at e'
  rw [e']
  exact P.1.map_sub_le (key c) ((map_mul _ _ _).trans_le ((mul_le_of_le_one_left' hf).trans (key c')))

theorem derivation_eq_zero_of_parameter_zero (hs : Algebra.IsSeparable k⟮t⟯ F) (D : Derivation k F F) (hD : D t = 0) : D = 0 := by
  have key : ∀ x ∈ k⟮t⟯, D x = 0 := fun x hx => by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => rwa [hx]
    | algebraMap a => exact D.map_algebraMap a
    | add x y _ _ a b => rw [map_add, a, b, add_zero]
    | inv x _ a => rw [D.leibniz_inv, a, smul_zero]
    | mul x y _ _ a b => rw [D.leibniz, a, b, smul_zero, smul_zero, add_zero]
  let E : Derivation k⟮t⟯ F F := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := fun c x => (D.leibniz c x).trans (by rw [key c c.2, smul_zero, add_zero]; rfl) }
    D.leibniz
  ext f
  have e := E.comp_aeval_eq f (minpoly k⟮t⟯ f)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at e
  exact e.resolve_left
    ((Algebra.IsSeparable.isSeparable k⟮t⟯ f).aeval_derivative_ne_zero (minpoly.aeval _ _))

theorem transcendental_of_order_one (P : Place2 k F) {u : F} (hu : P.ord2 u = 1) : Transcendental k u :=
  transcendental_iff_not_constant.2 (by
    rintro ⟨a, rfl⟩
    simp [P.order_algebraMap] at hu)

theorem exists_residue_add_uniformizer_mul (P : Place2 k F) {f : F} (hf : P.1 f ≤ 1) : ∃ (a : k) (g : F),
    P.1 g ≤ 1 ∧ f = algebraMap k F a + P.u * g :=
  ⟨P.ev f, _, val_div_uniformizer_le_one P (P.valuation_sub_ev_lt_one hf), by rw [mul_div_cancel₀ _ (uniformizer_ne_zero P), add_sub_cancel]⟩

end coordinateData.V

end
