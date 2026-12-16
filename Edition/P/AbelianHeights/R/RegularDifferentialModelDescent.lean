/- Reading edition
Combines base change, coefficient rescaling, and automorphism arguments to reduce descent
of regular differential models to compatibility and proportionality hypotheses.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField

private theorem form_eq_of_coord_coeff_eq {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : ImportedTopFormModel L K g} (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = m.coeff) : n.tripleForm = m.tripleForm := by
  simp only [ImportedTopFormModel.tripleForm, hc, hf]

private theorem form_smul_of_coeff_mul {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : ImportedTopFormModel L K g} (b : K) (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = b * m.coeff) : n.tripleForm = b • m.tripleForm := by
  simp only [ImportedTopFormModel.tripleForm, hc, hf, mul_smul]

private theorem number_field_endomorphism_bijective2 {L : Type} [Field L] [NumberField L] (f : L →+* L) :
    Function.Bijective f :=
  AlgHom.bijective f.toRatAlgHom

private theorem exists_restricted_aut_of_maps_to {L E' : Type} [Field L] [NumberField L] [Field E'] [Algebra L E']
    (Γ : E' ≃+* E') (hΓ : ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')) :
    ∃ γ : L ≃+* L, ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  choose f hf using hΓ
  have inj := (algebraMap L E').injective
  let F : L →+* L :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  exact ⟨RingEquiv.ofBijective F (number_field_endomorphism_bijective2 F), fun a => (hf a).symm⟩

private theorem exists_complex_embedding_extension {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (t : K →+* ℂ) : ∃ s : L →+* ℂ, s.comp (algebraMap K L) = t := by
  let : Algebra K ℂ := t.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let s : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.comp_algebraMap⟩

private def scaleModelCoefficient {g : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]
    (m : ImportedTopFormModel K E g) (b : E) (hb : b ≠ 0) : ImportedTopFormModel K E g where
  ring := m.ring ⊔ Algebra.adjoin K {b}
  ringFinitelyGenerated := m.ringFinitelyGenerated.sup ⟨{b}, by rw [Finset.coe_singleton]⟩
  isFractionRing := by
    have := m.isFractionRing
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) z
    exact ⟨Subalgebra.inclusion le_sup_left x, Subalgebra.inclusion le_sup_left y, rfl⟩
  coord j := Subalgebra.inclusion le_sup_left (m.coord j)
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := ⟨b * m.coeff, mul_mem (le_sup_right (a := m.ring)
    (Algebra.subset_adjoin (Set.mem_singleton b))) (le_sup_left (b := Algebra.adjoin K {b})
    m.coeff.2)⟩
  coeff_ne_zero := by
    intro h
    have h' : b * (m.coeff : E) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact hb h''
    · exact m.coeff_ne_zero (Subtype.ext h'')

private theorem form_ratio_under_automorphism {g : ℕ} {K L E E' : Type} [Field K] [Field L] [NumberField L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (normalForm4 : conjugateTopFormModel) (conjugacy : tripleFormRelationConjugation)
    (hProportional2 : ∀ m m' : ImportedTopFormModel L E' g, m.Regular2 → m'.Regular2 →
      ∃ a : L, a ≠ 0 ∧ m.tripleForm = algebraMap L E' a • m'.tripleForm)
    (m₀ : ImportedTopFormModel K E g) (m₀' m₁ : ImportedTopFormModel L E' g) (hm₁ : m₁.Regular2)
    (hc : ∀ j, (m₀'.coord j : E') = φ (m₀.coord j)) (hf : (m₀'.coeff : E') = φ m₀.coeff)
    (e : E') (he : e ≠ 0) (h1 : m₁.tripleForm ≠ 0) (hFormEq7 : m₀'.tripleForm = e • m₁.tripleForm)
    (Γ : E' ≃+* E') (hΓ : fixesImagePreservesScalars (L := L) φ Γ) :
    ∃ c : L, Γ e⁻¹ = algebraMap L E' c * e⁻¹ := by
  obtain ⟨γ, hγ⟩ := exists_restricted_aut_of_maps_to Γ hΓ.2
  obtain ⟨n₀, hn0Spec, hMainB0, -⟩ := normalForm4 g L E' γ Γ hγ m₀'
  obtain ⟨n₁, hMainA1, hMainB1, hMainC1⟩ := normalForm4 g L E' γ Γ hγ m₁
  have hn₀ : n₀.tripleForm = m₀'.tripleForm :=
    form_eq_of_coord_coeff_eq (fun j => by rw [hn0Spec, hc, hΓ.1]) (by rw [hMainB0, hf, hΓ.1])
  have hreg : n₁.Regular2 := fun s => by rw [hMainC1]; exact hm₁ _
  obtain ⟨κ, hκ, hKappaSpec3⟩ := hProportional2 n₁ m₁ hreg hm₁
  have hconj := conjugacy g L E' γ Γ hγ m₀' m₁ n₀ n₁ e hn0Spec hMainB0 hMainA1 hMainB1 hFormEq7
  rw [hn₀, hFormEq7, hKappaSpec3, smul_smul] at hconj
  have heq : e = Γ e * algebraMap L E' κ := smul_left_injective E' h1 hconj
  have hκ' : algebraMap L E' κ ≠ 0 := (map_ne_zero _).2 hκ
  refine ⟨κ, ?_⟩
  rw [map_inv₀]
  have hGammaNe3 : Γ e ≠ 0 := (map_ne_zero Γ).2 he
  field_simp
  linear_combination heq

theorem regular_model_descent_reduction : regularModelDescentOfEigenvectors := by
  intro hBC hCD normalForm4 triple_form_ne_zero conjugacy g K L E E' _ _ _ _ _ _ _ _ _ _ φ hcomp hProportional2 regular_of_val_le ⟨m₁, hm₁⟩ ⟨m₀⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨m₀', hc₀, hf₀, -⟩ := hBC g K L E E' φ hcomp m₀
  obtain ⟨-, e, he, hFormEq7⟩ := triple_form_ne_zero g L E' m₀' m₁
  have h1 : m₁.tripleForm ≠ 0 := (triple_form_ne_zero g L E' m₁ m₀').1
  obtain ⟨l, hl, b, hb⟩ := hCD K L E E' φ hcomp e⁻¹ (inv_ne_zero he)
    (form_ratio_under_automorphism φ normalForm4 conjugacy hProportional2 m₀ m₀' m₁ hm₁ hc₀ hf₀ e he h1 hFormEq7)
  have hbNe : b ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at hb
    rcases hb with h' | h'
    · exact hl ((map_eq_zero _).1 h')
    · exact inv_ne_zero he h'
  let m := scaleModelCoefficient m₀ b hbNe
  obtain ⟨m', hc', hf', hs'⟩ := hBC g K L E E' φ hcomp m
  have hScaleEq : m'.tripleForm = algebraMap L E' l • m₁.tripleForm := by
    have h2 : m'.tripleForm = φ b • m₀'.tripleForm :=
      form_smul_of_coeff_mul (φ b) (fun j => by rw [hc', hc₀]; rfl)
        (by rw [hf', hf₀]; exact map_mul φ b m₀.coeff)
    rw [h2, hb, hFormEq7, smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have hm' : m'.Regular2 := regular_of_val_le m' m₁ l hl hScaleEq hm₁
  refine ⟨m, fun t => ?_, m', hm', hc', hf', hs'⟩
  obtain ⟨s, rfl⟩ := exists_complex_embedding_extension (L := L) t
  rw [← hs']
  exact hm' s

end ArithmeticCore.AbelianHeights2
