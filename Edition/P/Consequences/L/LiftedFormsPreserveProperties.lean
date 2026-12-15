/- Reading edition
Shows that the spanning and closedness properties of a log-form system pass to its lifted
version on the enlarged coordinates, by reducing chart points to base slices.
-/

module
public import P.Consequences.L.LiftedValueFormulas

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem exists_base_of_inChart {ω : importedLogForms ρ} {L : Type} [Field L] [Algebra k L]
    {o' : Fin (dim S r + 1)} {x : Fin (dim S r + 1) → L} (hx : (liftedForms S ω).InChart2 o' x) :
    ∃ o, o' = leadingCoefficientSpace S r (o, none) ∧ ω.Λ o = ∅ := by
  obtain ⟨h1, h2⟩ := liftedLambda_eq_empty (S := S) (Λ := ω.Λ) hx.1
  refine ⟨((leadingCoefficientSpace S r).symm o').1, ?_, h2⟩
  rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem eqns_relations {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) {o : Fin (r + 1)} (ho : x (leadingCoefficientSpace S r (o, none)) = 1) (s : S)
    (t : Fin 2) : x (leadingCoefficientSpace S r (o, valueOrComplementIndex s t)) * x (leadingCoefficientSpace S r (o, den s t)) = 1 := by
  obtain ⟨h0, -, h2⟩ := unit_coordinate_relations hx o s
  rw [ho, one_pow] at h0 h2
  fin_cases t
  · simpa [valueOrComplementIndex, den] using h0
  · simpa [valueOrComplementIndex, den] using h2

private theorem inChart_base_slice {ω : importedLogForms ρ} {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    {o : Fin (r + 1)} (hx : (liftedForms S ω).InChart2 (leadingCoefficientSpace S r (o, none)) x) (hΛ : ω.Λ o = ∅) :
    ω.InChart2 o (fun l => x (leadingCoefficientSpace S r (l, none))) := by
  refine ⟨hΛ, hx.2.1, fun i => ?_⟩
  simpa [eqns, aeval_rename, Function.comp_def] using hx.2.2 (.inr (.inl (i, none)))

theorem spanning_liftedForms {ω : importedLogForms ρ} (h : ω.Spanning2) : (liftedForms S ω).Spanning2 := by
  intro L _ _ o' x hx D hD
  obtain ⟨o, rfl, hLambdaEmpty⟩ := exists_base_of_inChart hx
  have hx1 := hx.2.1
  have hrel := eqns_relations hx.2.2 hx1
  have hDz : ∀ l, D (x (leadingCoefficientSpace S r (l, none))) = 0 := by
    refine h L o _ (inChart_base_slice hx hLambdaEmpty) D fun a => ?_
    simpa [liftedValue_inl ω a o hx1] using hD (coeffIndexEquiv S ω.g (.inl a))
  have hnum : ∀ s t, D (x (leadingCoefficientSpace S r (o, valueOrComplementIndex s t))) = 0 := by
    intro s t
    have h0 := hD (coeffIndexEquiv S ω.g (.inr (s, t)))
    rw [liftedValue_inr ω s t o hx1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul_eq_one (hrel s t))
  have hden : ∀ s t, D (x (leadingCoefficientSpace S r (o, den s t))) = 0 := by
    intro s t
    have h0 := congrArg D (hrel s t)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnum, smul_zero, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one (hrel s t))
  have hcol : ∀ κ, D (x (leadingCoefficientSpace S r (o, κ))) = 0 := by
    rintro (_ | ⟨s, t⟩)
    · exact hDz o
    · fin_cases t
      · exact hnum s 0
      · exact hden s 0
      · exact hnum s 1
      · exact hden s 1
  intro j
  obtain ⟨⟨l, κ⟩, rfl⟩ := (leadingCoefficientSpace S r).surjective j
  rw [coord_eq_mul_base hx.2.2 hx1 l κ, Derivation.leibniz, hDz, hcol, smul_zero, smul_zero, add_zero]

theorem closed_liftedForms {ω : importedLogForms ρ} (h : ω.Closed2) : (liftedForms S ω).Closed2 := by
  intro L _ _ o' x hx a D D'
  obtain ⟨o, rfl, hLambdaEmpty⟩ := exists_base_of_inChart hx
  have hx1 := hx.2.1
  obtain ⟨e, rfl⟩ := (coeffIndexEquiv S ω.g).surjective a
  rcases e with a | ⟨s, t⟩
  · simp only [liftedValue_inl ω a o hx1]
    exact h L o _ (inChart_base_slice hx hLambdaEmpty) a D D'
  · have hrel := eqns_relations hx.2.2 hx1 s t
    simp only [liftedValue_inr ω s t o hx1]
    set v := x (leadingCoefficientSpace S r (o, valueOrComplementIndex s t))
    set u := x (leadingCoefficientSpace S r (o, den s t))
    have e1 := congrArg D hrel
    have e2 := congrArg D' hrel
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination (u * D' v) * e1 - (u * D v) * e2 - (D u * D' v - D' u * D v) * hrel

end ArithmeticResults.LogCotangent2.heightBoundTransfer
