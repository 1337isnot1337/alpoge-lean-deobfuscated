/- Reading edition
Identifies a polynomial graph ideal as the preimage under substitution and constructs a
quotient ring equivalence preserving primality and Krull dimension.
-/

module
public import P.Arithmetic.K.KrullDimensionOfPolynomialQuotients

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.CellDecomposition
open MvPolynomial

namespace GraphIdealPrimeAndDimension

variable {m k : ℕ}

def graphSubstitution (P : Fin k → MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin (m + k)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval (Fin.append X P)

theorem graph_substitution_rename (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin m) ℚ) :
    graphSubstitution P (rename (Fin.castAdd k) f) = f := by
  simp [graphSubstitution, aeval_rename, Function.comp_def, Fin.append_left, aeval_X_left_apply]

theorem graph_substitution_surjective (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Function.Surjective (graphSubstitution P) :=
  fun f => ⟨rename (Fin.castAdd k) f, graph_substitution_rename P f⟩

theorem sub_graph_substitution_mem_span (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin (m + k)) ℚ) :
    f - rename (Fin.castAdd k) (graphSubstitution P f) ∈
      Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i)) := by
  set J := Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))
  have h : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd k)).comp (graphSubstitution P)) =
      Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [graphSubstitution, Fin.append_left]
    · simp only [AlgHom.comp_apply, graphSubstitution, aeval_X, Fin.append_right, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have := Ideal.Quotient.eq.mp this.symm
  exact this

theorem graph_ideal_eq_comap (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    graphIdeal I P = I.comap (graphSubstitution P) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simpa [Ideal.mem_comap, graph_substitution_rename] using hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [graphSubstitution, aeval_rename, Function.comp_def, Fin.append_left, Fin.append_right, aeval_X_left_apply]
  · intro f hf
    have hsplit : f = (f - rename (Fin.castAdd k) (graphSubstitution P f)) + rename (Fin.castAdd k) (graphSubstitution P f) := by
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (sub_graph_substitution_mem_span P f))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

def graphQuotientEquiv (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    (MvPolynomial (Fin (m + k)) ℚ ⧸ graphIdeal I P) ≃+* (MvPolynomial (Fin m) ℚ ⧸ I) :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, graph_ideal_eq_comap]; rfl :
      graphIdeal I P = RingHom.ker ((Ideal.Quotient.mk I).comp
        (graphSubstitution P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)))).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (graph_substitution_surjective P)))

end GraphIdealPrimeAndDimension

open GraphIdealPrimeAndDimension in
theorem graph_ideal_prime_and_dimension : GraphIdealPrimeAndDimension := by
  intro m k I P
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv (graphQuotientEquiv I P)⟩
  rw [graph_ideal_eq_comap]
  constructor
  · intro h
    have hs : Function.Surjective
        (graphSubstitution P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) := graph_substitution_surjective P
    have hk : RingHom.ker (graphSubstitution P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) ≤
        I.comap (graphSubstitution P) := fun x hx => by
      have hx' : graphSubstitution P x = 0 := hx
      simp [Ideal.mem_comap, hx']
    have := Ideal.map_isPrime_of_surjective hs hk
    have e : Ideal.map (graphSubstitution P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)
        (I.comap (graphSubstitution P)) = I := Ideal.map_comap_of_surjective _ hs I
    rwa [e] at this
  · intro h
    exact Ideal.comap_isPrime (graphSubstitution P) I

end ArithmeticCore.IntegralPointCounting2.CellDecomposition
