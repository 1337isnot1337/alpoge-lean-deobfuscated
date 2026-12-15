/- Reading edition
Defines cone data, models with generators and equations, nonsingularity certificates and
the existence statements linking them, including a normalization making the denominator's
leading coefficient in the first variable nonzero.
-/

module

public import P.AbelianHeights.P.ProjectionLiftInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

open MvPolynomial ArithmeticCore.V.Vojta Fintype

variable {ι α β γ : Type} [Fintype α] [Fintype β]

def transcendentalExtension {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) (w : ι → K) : Option ι → L :=
  fun o => o.elim T fun i => algebraMap K L (w i)

def forms2 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S]
    (x : Option ι → S) : Fin m → S :=
  fun j => ∑ q, (ℓ j q : S) * weightedTripleMonomial ρ θ u x q

structure Cone {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  y : L
  Y : MvPolynomial (Option ι) ℤ
  den : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ UnivariateCoefficientBound s F ∧ (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded2 s Y ∧ Bounded2 s den
  ne_zero : 0 < wt ∧ 0 < lead ∧ aeval w den ≠ 0
  monic : F.Monic
  homogeneous : ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)
  indep : AlgebraicIndependent ℚ (forms2 ℓ ρ θ u (transcendentalExtension T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y = 0 ↔ F ∣ P
  integral : ∀ q, ∃ W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), W.Monic ∧ UnivariateCoefficientBound s W ∧
    W.eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom ((lead : L) * weightedTripleMonomial ρ θ u (transcendentalExtension T w) q) = 0
  primal : (algebraMap K L (aeval w den)) * y = aeval (transcendentalExtension T w) Y ∧
    ∀ o, transcendentalExtension T w o ∈ IntermediateField.adjoin (gen (forms2 ℓ ρ θ u (transcendentalExtension T w))) {y}

structure ImportedModel {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (v : γ → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  polys4 : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  off : MvPolynomial ι ℤ
  y : L
  size : n + wt + lead ≤ s ∧ UnivariateCoefficientBound s F ∧ Bounded2 s Δ ∧ (∀ o, UnivariateCoefficientBound s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ Bounded2 s off ∧ N ≤ s ∧ (∀ k, UnivariateCoefficientBound s (polys4 k) ∧ UnivariateCoefficientBound s (eqn k)) ∧
    (∀ i, Bounded2 s (rel i)) ∧ ∀ i, s ≤ i → rel i = 0
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  indep : AlgebraicIndependent ℚ (forms2 ℓ ρ θ u (transcendentalExtension T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y = 0 ↔ F ∣ P
  hEval55 : ∀ o, (num o).eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y =
    aeval (forms2 ℓ ρ θ u (transcendentalExtension T w)) Δ * transcendentalExtension T w o
  unit : ∃ (i : β) (j : γ) (a : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (k : ℕ),
    a.eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y *
      (transcendentalExtension T w none * transcendentalExtension T w (some (u i)) * transcendentalExtension T w (some (v j))) =
        aeval (forms2 ℓ ρ θ u (transcendentalExtension T w)) Δ ^ k
  baseEval : (∀ j, (polys4 (base j)).eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y =
      aeval (forms2 ℓ ρ θ u (transcendentalExtension T w)) Δ * forms2 ℓ ρ θ u (transcendentalExtension T w) j) ∧
    ∀ q, (polys4 (product q)).eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y =
      aeval (forms2 ℓ ρ θ u (transcendentalExtension T w)) Δ * ((lead : L) * weightedTripleMonomial ρ θ u (transcendentalExtension T w) q)
  eqnEval : ∀ k, (eqn k).eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom
    ((polys4 k).eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y / aeval (forms2 ℓ ρ θ u (transcendentalExtension T w)) Δ) = 0
  relations : RingHom.ker (aeval (R := ℚ) fun k => (polys4 k).eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y /
      aeval (forms2 ℓ ρ θ u (transcendentalExtension T w)) Δ) =
    Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i))
  closed : IsIntegrallyClosed (Specialization12.rationalAdjoin fun k => (polys4 k).eval₂ (aeval (forms2 ℓ ρ θ u (transcendentalExtension T w))).toRingHom y /
      aeval (forms2 ℓ ρ θ u (transcendentalExtension T w)) Δ)
  jet_block_map_eq_top : ∀ (L' : Type) [Field L'] (x : ι → L'), Specialises2 w x → aeval x off ≠ 0 →
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

section
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {v : γ → ι} {T : L}

def ImportedModel.value2 (M : ImportedModel s ρ w θ u v T n) : Fin M.N → L :=
  fun k => (M.polys4 k).eval₂ (aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w))).toRingHom M.y /
    aeval (forms2 M.ℓ ρ θ u (transcendentalExtension T w)) M.Δ

structure SmoothnessCertificate (s' : ℕ) (M : ImportedModel s ρ w θ u v T n) where
  res : MvPolynomial (Fin (n + 1)) ℤ
  rel : ℕ → MvPolynomial (Fin M.N) ℤ
  size : Bounded2 s' res
  ne_zero : res ≠ 0
  hRelEvalZero : ∀ i, aeval M.value2 (rel i) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin M.N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ M.base) M.Δ = 0 →
    aeval (z ∘ M.base ∘ Fin.succ) res ≠ 0 → hasNonsingularMinor (n + 2) rel z (· ≠ 0)
end

def ConeExists : Prop := ∀ G, Good G → ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G → ∀ (E : IndependentParameterField) (s ρ : ℕ) (ι α β : Type) [Fintype ι]
  [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (T : E.τ → α), E.StructuralData s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra E.K L) (X : L) (n : ℕ), Transcendental E.K X ∧
      Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u X n)

def ModelFromCone : Prop := ∀ G, Good G → ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G → ∀ (E : IndependentParameterField) (s ρ n : ℕ) (ι α β γ L : Type)
  [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (X : L), E.StructuralData s w → card α + card β + ρ ≤ s → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    Transcendental E.K X →
    Cone s ρ w θ u X n → Nonempty (ImportedModel (G^[99 ^ 2] s) ρ w θ u v X n)

def LeadingCoeffNormalization : Prop := ∀ G, Good G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type) [Fintype α] [Fintype β] [Field K]
  [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (X : L),
    ImportedModel s ρ w θ u v X n → ∃ M : ImportedModel (G^[99 ^ 2] s) ρ w θ u v X n,
      M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0

def SmoothResultantExists : Prop := primeAvoidsJacobianMinor → ∀ G, Good G → ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.QuantitativeInputs G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type)
  [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι)
  (v : γ → ι) (X : L) (M : ImportedModel s ρ w θ u v X n), M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0 →
    Nonempty (SmoothnessCertificate (G^[99 ^ 2] s) M)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift
