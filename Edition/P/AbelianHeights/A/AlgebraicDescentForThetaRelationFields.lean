/- Reading edition
Uses linear functionals on coefficients and homogenized polynomial relations to descend
algebraic fractions to the base field under hypotheses on the extended theta relation
ideal.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

section MainSection

variable {ι L K : Type*} [Field L] [Field K]

private def mapCoeffsAddHom (f : K →+ L) (q : MvPolynomial ι K) : MvPolynomial ι L :=
  ∑ m ∈ q.support, monomial m (f (q.coeff m))

private theorem coeff_mapCoeffsAddHom (f : K →+ L) (q : MvPolynomial ι K) (n : ι →₀ ℕ) :
    (mapCoeffsAddHom f q).coeff n = f (q.coeff n) := by
  classical
  simp only [mapCoeffsAddHom, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

private def IsLinearOverEmbedding (i : L →+* K) (f : K →+ L) : Prop :=
  ∀ c z, f (i c * z) = c * f z

private theorem IsLinearOverEmbedding.comp_mulLeft {i : L →+* K} {f : K →+ L} (hf : IsLinearOverEmbedding i f)
    (w : K) : IsLinearOverEmbedding i (f.comp (AddMonoidHom.mulLeft w)) := by
  intro c z
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]
  rw [mul_left_comm, hf]

private theorem mapCoeffsAddHom_add (f : K →+ L) (q r : MvPolynomial ι K) :
    mapCoeffsAddHom f (q + r) = mapCoeffsAddHom f q + mapCoeffsAddHom f r := by
  ext n
  simp [coeff_mapCoeffsAddHom]

private theorem apply_coeff_functional_zero (f : K →+ L) : mapCoeffsAddHom f (0 : MvPolynomial ι K) = 0 := by
  ext n
  simp [coeff_mapCoeffsAddHom]

private theorem apply_coeff_functional_C_mul (f : K →+ L) (w : K) (q : MvPolynomial ι K) :
    mapCoeffsAddHom f (C w * q) = mapCoeffsAddHom (f.comp (AddMonoidHom.mulLeft w)) q := by
  ext n
  simp only [coeff_mapCoeffsAddHom, coeff_C_mul, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_mulLeft]

private theorem apply_coeff_functional_X_mul (f : K →+ L) (j : ι) (q : MvPolynomial ι K) :
    mapCoeffsAddHom f (X j * q) = X j * mapCoeffsAddHom f q := by
  classical
  ext n
  rw [coeff_mapCoeffsAddHom, coeff_X_mul', coeff_X_mul']
  split_ifs
  · rw [coeff_mapCoeffsAddHom]
  · rw [map_zero]

private theorem apply_coeff_functional_map {i : L →+* K} {f : K →+ L} (hf : IsLinearOverEmbedding i f)
    (p : MvPolynomial ι L) : mapCoeffsAddHom f (map i p) = C (f 1) * p := by
  ext n
  rw [coeff_mapCoeffsAddHom, coeff_map, coeff_C_mul, ← mul_one (i (p.coeff n)), hf, mul_comm]

private theorem apply_coeff_functional_map_sub_mul {i : L →+* K} {f : K →+ L} (hf : IsLinearOverEmbedding i f)
    (a b : MvPolynomial ι L) (α : K) :
    mapCoeffsAddHom f (map i a - C α * map i b) = C (f 1) * a - C (f α) * b := by
  ext n
  rw [coeff_mapCoeffsAddHom, coeff_sub, coeff_C_mul, coeff_map, coeff_map, map_sub, coeff_sub,
    coeff_C_mul, coeff_C_mul, ← mul_one (i (a.coeff n)), hf, mul_comm α, hf]
  ring

private def allCoeffFunctionalsMem (i : L →+* K) (P : Ideal (MvPolynomial ι L)) (q : MvPolynomial ι K) :
    Prop :=
  ∀ f : K →+ L, IsLinearOverEmbedding i f → mapCoeffsAddHom f q ∈ P

private def coeffFunctionalIdeal (i : L →+* K) (P : Ideal (MvPolynomial ι L)) :
    Ideal (MvPolynomial ι K) where
  carrier := {q | allCoeffFunctionalsMem i P q}
  add_mem' := fun {q r} hq hr f hf => by
    rw [mapCoeffsAddHom_add]
    exact P.add_mem (hq f hf) (hr f hf)
  zero_mem' := fun f _ => by
    rw [apply_coeff_functional_zero]
    exact P.zero_mem
  smul_mem' := fun r q hq => by
    change allCoeffFunctionalsMem i P (r * q)
    induction r using MvPolynomial.induction_on with
    | C w =>
      intro f hf
      rw [apply_coeff_functional_C_mul]
      exact hq _ (hf.comp_mulLeft w)
    | add r s hr hs =>
      intro f hf
      rw [add_mul, mapCoeffsAddHom_add]
      exact P.add_mem (hr f hf) (hs f hf)
    | mul_X r j hr =>
      intro f hf
      rw [mul_comm r, mul_assoc, apply_coeff_functional_X_mul]
      exact P.mul_mem_left _ (hr f hf)

private theorem mem_coeff_functional_ideal {i : L →+* K} {P : Ideal (MvPolynomial ι L)}
    {q : MvPolynomial ι K} : q ∈ coeffFunctionalIdeal i P ↔ allCoeffFunctionalsMem i P q :=
  Iff.rfl

private theorem map_le_coeff_functional_ideal (i : L →+* K) (P : Ideal (MvPolynomial ι L)) :
    Ideal.map (MvPolynomial.map i) P ≤ coeffFunctionalIdeal i P := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  rw [Ideal.mem_comap, mem_coeff_functional_ideal]
  intro f hf
  rw [apply_coeff_functional_map hf]
  exact P.mul_mem_left _ hp

private theorem exists_functional_ne_zero_at_one (i : L →+* K) :
    ∃ f : K →+ L, IsLinearOverEmbedding i f ∧ f 1 ≠ 0 := by
  let _ : Algebra L K := i.toAlgebra
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L K, φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff L (1 : K)).mp h)
  refine ⟨φ.toAddMonoidHom, fun c z => ?_, hφ⟩
  have h : i c * z = c • z := (Algebra.smul_def c z).symm
  change φ (i c * z) = c * φ z
  rw [h, map_smul, smul_eq_mul]

private theorem exists_functional_separating_scalar (i : L →+* K) {v : K} (hWitness : v ∉ Set.range i) :
    ∃ f : K →+ L, IsLinearOverEmbedding i f ∧ f 1 = 0 ∧ f v ≠ 0 := by
  let _ : Algebra L K := i.toAlgebra
  let W : Submodule L K := Submodule.span L {1}
  have hNeZero : W.mkQ v ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    refine hWitness ⟨c, ?_⟩
    rw [← hc, Algebra.smul_def, mul_one]
    rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L (K ⧸ W), φ (W.mkQ v) ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeZero ((Module.forall_dual_apply_eq_zero_iff L _).mp h)
  refine ⟨(φ ∘ₗ W.mkQ).toAddMonoidHom, fun c z => ?_, ?_, hφ⟩
  · have h : i c * z = c • z := (Algebra.smul_def c z).symm
    change (φ ∘ₗ W.mkQ) (i c * z) = c * (φ ∘ₗ W.mkQ) z
    rw [h, map_smul, smul_eq_mul]
  · change φ (W.mkQ 1) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span rfl),
      map_zero]

private theorem mem_of_ne_zero_C_mul_mem {P : Ideal (MvPolynomial ι L)} {c : L} (hc : c ≠ 0)
    {b : MvPolynomial ι L} (h : C c * b ∈ P) : b ∈ P := by
  have h' := P.mul_mem_left (C c⁻¹) h
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h'

private theorem mem_of_map_mem_coeff_functional_ideal (i : L →+* K) {P : Ideal (MvPolynomial ι L)}
    {h : MvPolynomial ι L} (hh : map i h ∈ coeffFunctionalIdeal i P) : h ∈ P := by
  obtain ⟨f, hf, hf1⟩ := exists_functional_ne_zero_at_one i
  have h' := mem_coeff_functional_ideal.mp hh f hf
  rw [apply_coeff_functional_map hf] at h'
  exact mem_of_ne_zero_C_mul_mem hf1 h'

private theorem descend_scalar_relation_mod_ideal (i : L →+* K) {P : Ideal (MvPolynomial ι L)}
    {a b : MvPolynomial ι L} {α : K} (hab : map i a - C α * map i b ∈ coeffFunctionalIdeal i P)
    (hb : b ∉ P) : ∃ c : L, a - C c * b ∈ P := by
  by_cases hα : α ∈ Set.range i
  · obtain ⟨c, rfl⟩ := hα
    refine ⟨c, mem_of_map_mem_coeff_functional_ideal i ?_⟩
    rwa [map_sub, map_mul, map_C]
  · obtain ⟨f, hf, hf1, hfα⟩ := exists_functional_separating_scalar i hα
    have h := mem_coeff_functional_ideal.mp hab f hf
    rw [apply_coeff_functional_map_sub_mul hf, hf1, C_0, zero_mul, zero_sub, P.neg_mem_iff] at h
    exact absurd (mem_of_ne_zero_C_mul_mem hfα h) hb

end MainSection

section Roots

variable {ι L : Type*} [Field L]

private def homogenize9 (p : Polynomial L) (a b : MvPolynomial ι L) : MvPolynomial ι L :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * a ^ j * b ^ (p.natDegree - j)

private theorem map_homogenize2 {R : Type*} [CommRing R] (φ : MvPolynomial ι L →+* R)
    (p : Polynomial L) (a b : MvPolynomial ι L) (x : R) (hx : φ a = x * φ b) :
    φ (homogenize9 p a b) = φ b ^ p.natDegree * p.eval₂ (φ.comp C) x := by
  rw [homogenize9, map_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, map_pow, hx, RingHom.comp_apply, mul_pow,
    ← pow_mul_pow_sub (φ b) hj']
  ring

private theorem complex_algebraic_root_mem_range {E : Type*} [Field E] (e : ℂ →+* E)
    {q : Polynomial ℂ} (hq : q ≠ 0) {x : E} (hx : q.eval₂ e x = 0) : ∃ α : ℂ, x = e α := by
  have h := congrArg (Polynomial.eval₂ e x)
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := q)))
  rw [hx, ← Polynomial.coe_eval₂RingHom, map_mul, map_multiset_prod, Multiset.map_map] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_eq_zero,
      Polynomial.leadingCoeff_eq_zero] at h0
    exact absurd h0 hq
  · obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
    simp only [Function.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at hy
    exact ⟨y, hy⟩

private theorem algebraic_fraction_mem_base {F : Type*} [Field F] [Algebra L F]
    (i : L →+* ℂ) (ρ : MvPolynomial ι L →ₐ[L] F) (Q : Ideal (MvPolynomial ι ℂ)) (hQ : Q.IsPrime)
    (hle : ∀ p ∈ RingHom.ker ρ, map i p ∈ Q) (hLeMap : Q ≤ Ideal.map (map i) (RingHom.ker ρ))
    (a b : MvPolynomial ι L) (hb : ρ b ≠ 0) (hk : IsAlgebraic L (ρ a / ρ b)) :
    ∃ c : L, ρ a / ρ b = algebraMap L F c := by
  obtain ⟨p, hp0, hpk⟩ := hk
  have hbNotKer : b ∉ RingHom.ker ρ := fun h => hb (RingHom.mem_ker.mp h)
  have hH : homogenize9 p a b ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker]
    have h := map_homogenize2 ρ.toRingHom p a b (ρ a / ρ b) (div_mul_cancel₀ _ hb).symm
    have hC : ρ.toRingHom.comp C = algebraMap L F := by
      ext c
      have := ρ.commutes c
      rw [MvPolynomial.algebraMap_eq] at this
      exact this
    rw [hC, ← Polynomial.aeval_def, hpk, mul_zero] at h
    exact h
  let ψ : MvPolynomial ι ℂ →+* FractionRing (MvPolynomial ι ℂ ⧸ Q) :=
    (algebraMap (MvPolynomial ι ℂ ⧸ Q) (FractionRing (MvPolynomial ι ℂ ⧸ Q))).comp
      (Ideal.Quotient.mk Q)
  have hψ : ∀ q, ψ q = 0 ↔ q ∈ Q := fun q => by
    change algebraMap _ _ (Ideal.Quotient.mk Q q) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hb' : ψ (map i b) ≠ 0 := fun h =>
    hbNotKer (mem_of_map_mem_coeff_functional_ideal i (map_le_coeff_functional_ideal i _ (hLeMap ((hψ _).mp h))))
  set κ := ψ (map i a) / ψ (map i b) with hκ
  have hEvalZero : p.eval₂ ((ψ.comp C).comp i) κ = 0 := by
    have h := map_homogenize2 (ψ.comp (map i)) p a b κ (div_mul_cancel₀ _ hb').symm
    have hC : (ψ.comp (map i)).comp C = (ψ.comp C).comp i := by
      ext c
      simp only [RingHom.comp_apply, map_C]
    rw [hC, RingHom.comp_apply, (hψ _).mpr (hle _ hH)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hb')
  rw [← Polynomial.eval₂_map] at hEvalZero
  obtain ⟨α, hα⟩ := complex_algebraic_root_mem_range (ψ.comp C) (Polynomial.map_ne_zero hp0) hEvalZero
  have hsub : map i a - C α * map i b ∈ Q := by
    rw [← hψ, map_sub, map_mul, ← RingHom.comp_apply ψ C, ← hα, hκ, div_mul_cancel₀ _ hb',
      sub_self]
  obtain ⟨c, hc⟩ := descend_scalar_relation_mod_ideal i (map_le_coeff_functional_ideal i _ (hLeMap hsub)) hbNotKer
  refine ⟨c, ?_⟩
  rw [RingHom.mem_ker, map_sub, map_mul, sub_eq_zero] at hc
  have hRhoC : ρ (C c) = algebraMap L F c := by
    have := ρ.commutes c
    rwa [MvPolynomial.algebraMap_eq] at this
  rw [div_eq_iff hb, hc, hRhoC]

private theorem adjoin_mem_has_fraction_representation {F : Type*} [Field F] [Algebra L F]
    (ρ : MvPolynomial ι L →ₐ[L] F) {s : Set F}
    (hs : ∀ x ∈ s, ∃ a b, ρ b ≠ 0 ∧ x = ρ a / ρ b) {x : F}
    (hx : x ∈ IntermediateField.adjoin L s) : ∃ a b, ρ b ≠ 0 ∧ x = ρ a / ρ b := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c =>
    refine ⟨C c, 1, by simp, ?_⟩
    have := ρ.commutes c
    rw [MvPolynomial.algebraMap_eq] at this
    rw [this, map_one, div_one]
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + b * a', b * b', by simp [hb, hb'], ?_⟩
    rw [div_add_div _ _ hb hb', map_add, map_mul, map_mul, map_mul]
  | inv x _ hx =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    by_cases ha : ρ a = 0
    · exact ⟨0, 1, by simp, by simp [ha]⟩
    · exact ⟨b, a, ha, inv_div _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    rw [div_mul_div_comm, map_mul, map_mul]

end Roots

theorem theta_field_descent_of_prime_relations : RationalityFromPrimality := by
  intro hprime g M hM τ hτ L _ _ i _ _ hiBound _ F _ _ ρ hcone k hk
  have hQ : (thetaRelationIdeal ℂ (RingHom.id ℂ) τ M).IsPrime := by
    have h := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
    have he : thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) =
        thetaRelationIdeal ℂ (RingHom.id ℂ) τ M := by
      simp only [thetaRelationIdeal2, thetaRelationIdeal, one_mul, Equiv.refl_apply]
    rwa [he] at h
  have hle : ∀ p ∈ RingHom.ker ρ, map i p ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ M := by
    intro p hp
    rw [hcone] at hp
    rw [← hiBound]
    exact Ideal.mem_map_of_mem _ hp
  have hLeMap : thetaRelationIdeal ℂ (RingHom.id ℂ) τ M ≤ Ideal.map (map i) (RingHom.ker ρ) := by
    rw [hcone, hiBound]
  obtain ⟨a, b, hb, hab⟩ := adjoin_mem_has_fraction_representation ρ (x := (k : F)) (fun x hx => by
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨_, _, h0, rfl⟩) k.2
  have hkAlgebraic : IsAlgebraic L (k : F) := by
    obtain ⟨p, hp0, hpk⟩ := hk
    refine ⟨p, hp0, ?_⟩
    have h := congrArg (algebraMap (thetaFunctionField hM ρ) F) hpk
    rwa [map_zero, ← Polynomial.aeval_algebraMap_apply] at h
  rw [hab] at hkAlgebraic
  obtain ⟨c, hc⟩ := algebraic_fraction_mem_base i ρ _ hQ hle hLeMap a b hb hkAlgebraic
  exact ⟨c, Subtype.ext (by rw [hab, hc]; rfl)⟩

end ArithmeticCore.AbelianHeights2
