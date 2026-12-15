import RationalAbc.AffineInterpolation

/-!
# The projective input to one exchange

We use the projective laws and pair identity, a level system, the
coordinate experiment and metric cone interpretations of the fibre
operations. Under these assumptions the disjoint-set test follows.
-/

open scoped NNReal
open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {A : ArithmeticData} {P : Nat.Primes} [Fact (P : ℕ).Prime] {G : Geometry A P}
  [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
  {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation (AlgebraicClosure (ZMod (P : ℕ))) (A.Fibre P) Y)
  (cone : ConeOperations G) (add_eq : ∀ x y, G.add x y = x ⊞₂ y)
  (post : Selection.LocalComposition A)

-- Project 11 · P.M78494 · lines 37–61
-- Project 11 · P.M54853 · lines 100–101
/-- Restrict to residues. The pairing laws use `cone` and the identification
of addition with the box sum. Local composition supplies the unit shear. -/
def restrictToResidues : Interpolation G where
  interpolate := J.affine
  indexed := J.indexedAffine
  indexed_eq := J.indexedAffine_eq
  norm_le T z s := by
    simp only [cone.norm_eq]
    exact J.affine_norm_le T z s
  inner_le T z s u := by
    simp only [cone.inner_eq]
    exact J.affine_inner_le T z s u
  superadditive h x y := by
    simp only [cone.inner_eq, add_eq]
    exact coneInner_add_le_box h x y
  norm_square x := by rw [cone.inner_eq, cone.norm_eq, coneInner_self]
  uniform_shear := uniform_shear_of_localComposition (p := (P : ℕ)) post

-- Project 11 · P.M78494 · lines 63–74
theorem interpolation_test : InterpolationTest (J.restrictToResidues cone add_eq post) := by
  intro T T' hd h3 a r q _ ξ hξ s
  simp only [restrictToResidues, cone.norm_eq, cone.distance_eq, cone.scale_eq, cone.inner_eq, add_eq]
  exact J.affine_disjoint_test hd h3 a r q ξ hξ s

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (U : LevelSystem G n η Λ)

-- Project 11 · P.M89833 · lines 71–79
/-- Adapt the archive’s pair identity to the operators of `G` and `J`. The
projective quantifiers include infinity. No archive instance is supplied. -/
def ProjectivePairIdentity : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n))
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (s : OnePoint (ZMod (P : ℕ))),
    A.uniform (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := J.interpolate (N.map (projectiveEmbedding P))
      (fun v => G.scale (levelLo η l).toNNReal
        (shiftedPairCombination U l j E₁ E₂ (invFun (projectiveEmbedding P) v))) (projectiveEmbedding P s)
    G.norm h ^ 2 = N.card ^ 2 * levelLo η l ^ 2 * (2 * j + 1) * logRatio η -
      2 * N.card * levelLo η l * (levelHi η l - levelLo η l) + (levelHi η l ^ 2 - levelLo η l ^ 2) ∧
    A.distance P h (G.scale ((N.card : ℝ≥0) * (levelLo η l).toNNReal) (shiftedPairCombination U l j E₁ E₂ s)) ^ 2 =
      levelHi η l ^ 2 - levelLo η l ^ 2

-- Project 11 · P.M78494 · lines 115–125
/-- Apply the projective identities at finite points and use congruence
to replace the extended data by their affine version. -/
theorem fibre_identity (pair : J.ProjectivePairIdentity U) :
    FibreInterpolationIdentity (J.restrictToResidues cone add_eq post) U := by
  intro l j E₁ E₂ T s hE h3
  have h := pair l j E₁ E₂ (T.map ⟨(↑), OnePoint.coe_injective⟩) s hE (by rwa [Finset.card_map])
  have e := J.affine_of_projective T
    (fun v => G.scale (levelLo η l).toNNReal (shiftedPairCombination U l j E₁ E₂ v)) s
  simp only [e, Finset.card_map] at h
  exact h

/-- With the coordinate experiment, the geometric laws and the projective
pair identity give a single exchange for the resulting affine interpolation. -/
theorem single_exchange (h : ResidueSampling.fromArithmetic A = ResidueSampling.Coordinates.experiment)
    (pair : J.ProjectivePairIdentity U) :
    SingleExchange (J.restrictToResidues cone add_eq (Selection.localComposition_of_coordinates h)) U :=
  single_exchange_of_coordinates _ U h cone (J.interpolation_test cone add_eq _)
    (J.fibre_identity cone add_eq _ U pair)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
