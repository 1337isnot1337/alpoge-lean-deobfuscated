/- Reading edition
Shows that high-weight derivatives kill truncated polynomials and constructs a projection
onto the truncated dual that matches support restrictions with annihilators and
multiplication by character polynomials with translation.
-/

module
public import P.CoordinateModels.G.GradedHomomorphismCoefficientBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {N : ℝ}

theorem deriv_eq_zero_of_weight_ge {I : WittMultiIndex dep} (hI : N ≤ indexWeight p 1 I) (Q : truncatedSpace p dep K N) : D p K I Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨b, hb, hab⟩ := slot_degree_of_mem_diff_support ha
  refine (mem_weight_lt_iff.1 Q.2 b hb).not_ge (hI.trans ?_)
  rw [indexWeight_eq_slotVectorWeight 1 b, hab, ← slot_degree_add, ← indexWeight_eq_slotVectorWeight, multiIndexWeight_add]
  exact le_add_of_nonneg_left (indexWeight_nonneg (fun _ => zero_le_one) a)

theorem prime_le_indexWeight_of_overflow {I : WittMultiIndex dep} {l : ι} (h : p ^ dep l ≤ slotDegree p I l) : (p : ℝ) ≤ indexWeight p 1 I := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (p : ℝ) ^ dep l ≤ slotDegree p I l := by exact_mod_cast h
  simp only [indexWeight_eq_sum, Pi.one_apply, one_mul]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ l))
  rw [le_div_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : CoordPolynomial A dep} {ν : ι → ℕ → A}

theorem map_restrictSupport_eq_annihilator (h : IsWittExponential p T) (hν : ∀ l i, ν l i ∈ coeffSpan p K T (Pi.single l (p ^ i)))
    (hT : weightedCoeffBound p K ν T) (ε : A →ₗ[K] TruncatedDual p dep K N) (hε : ∀ I, ε (T.coeff I) = conjugationEndomorphism p K N I)
    (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : WittMultiIndex dep | S (reversedSlotDegree p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ S (slotDegree p a)}) := by
  rw [annihilator_restrictSupport_eq_span]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.span_le.2 ?_ : coeffSpan p K T (reversedSlotDegree p a) ≤
      (Submodule.span K (conjugationEndomorphism p K N '' {I : WittMultiIndex dep | ¬ S (slotDegree p I)}ᶜ)).comap ε)
      (gen_monomial_mem_coeffSpan h hν a)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨I, fun hn => hn (hI ▸ ha), (hε I).symm⟩)
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, hPhiSpec⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a (ha : reversedSlotDegree p a = slotDegree p I) => ?_) hφ, ?_⟩
    · show S (reversedSlotDegree p a)
      exact ha ▸ not_not.1 hI
    · rw [LinearMap.comp_apply, hPhiSpec, hε]
end image

variable (p K N) in
def is_trivial_scaling : Module.End K (truncatedSpace p dep K N) →ₗ[K] TruncatedDual p dep K N := LinearMap.llcomp K _ _ _ (conjugationEndomorphism p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem unitFunctional_mul (u u' : Module.End K (truncatedSpace p dep K N)) :
    is_trivial_scaling p K N (u * u') = u'.dualMap (is_trivial_scaling p K N u) := rfl

theorem exists_truncation_map_annihilator [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) (hN : N ≤ p) :
    ∃ π : CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : WittMultiIndex dep | S (reversedSlotDegree p a)}).map π =
        truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ S (slotDegree p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (CoordPolynomial K dep)), B.map π = truncatedAnnihilator p dep K N M →
        (B.map (LinearMap.mulLeft K (integerCharacterPolynomial p dep c K z))).map π =
          truncatedAnnihilator p dep K N (M.comap (translateWitt dep K (integerWittPoint p K z)).toLinearMap) := by
  obtain ⟨t, ht, hTruncation, hOperatorSpec⟩ := exists_truncated_operator_family (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hRealization, hVal⟩ := ht.exists_universal_realization
  have hpZero : (p : A) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K A) (CharP.cast_eq_zero K p)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hCoeffZero : ∀ I l i, dep l ≤ i → p ^ i ≤ slotDegree p I l → T.coeff I = 0 := fun I l i hi hle => by
    have hNLe := hN.trans (prime_le_indexWeight_of_overflow ((Nat.pow_le_pow_right hp1 hi).trans hle))
    refine hf ((hRealization I).trans ((LinearMap.ext fun Q => Subtype.ext ?_).trans (map_zero f).symm))
    exact (hTruncation I Q).trans (deriv_eq_zero_of_weight_ge hNLe Q)
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hNuSpec⟩ := hT.exists_restricted_action hc K (Finset.univ.sup dep) fun I l => hCoeffZero I l _ (hM l)
  have hNuZero : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    have hbot : coeffSpan p K T (Pi.single l (p ^ i)) = ⊥ := Submodule.span_eq_bot.2
      fun _ ⟨I, hI, e⟩ => e.trans (hCoeffZero I l i hi (by simp [hI]))
    simpa [hbot] using hν l i
  have hgr : weightedCoeffBound p K ν T := hNuSpec ▸ weightedCoeffBound_prod_branchSelector hpZero hNuZero _
  have hε : ∀ I, ((is_trivial_scaling p K N).comp f.toLinearMap) (T.coeff I) = conjugationEndomorphism p K N I := by
    intro I
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hRealization, coeffFunctional_apply,
      ← constant_coeff_diff (p := p) I (Q : CoordPolynomial K dep), ← hTruncation]
    rfl
  refine ⟨_, map_restrictSupport_eq_annihilator hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (integerCharacterPolynomial p dep c K z)) = val t (integerWittPoint p K z) := by
    rw [gen_productPoly_eq_ev hc.zero hNuZero hM, ← hNuSpec, ← hVal, CoordinateFamily.map_integer_family]
  have hinv : ∀ y y' : CoordinateFamily p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q =>
    Subtype.ext (by rw [hOperatorSpec, hOperatorSpec, ← translate_witt_add, hy, translate_witt_zero]; rfl)
  rw [← annihilator_map_dualMap_eq_comap (hOperatorSpec (integerWittPoint p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    mul_comm (integerCharacterPolynomial p dep c K z) φ, map_mul, he, unitFunctional_mul]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
