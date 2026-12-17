/- Reading edition
Shows that for equivariant evaluations, the approximation relation holds once the defining
distance bound is verified for a single uniform pair of random inputs. The sum of the pair
is again uniform. Warning: the `NondegeneratePair` namespace and the `nondegenerate`
lemma names state uniformity, not nondegeneracy.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.NondegeneratePair
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

theorem nondegenerate_pair_add_left {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 fun ω => E ω + E' ω := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := nondegenerate_comp_equiv h e
  exact nondegenerate_fst_of_pair h2

theorem approxLe_of_equivariant_witness {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E₀ partnerInput : SampleDomain → Γ} (h₀ : Uniform2 (pair2 E₀ partnerInput))
    {δ : ℝ} (hd : dist (x (fun ω => E₀ ω + partnerInput ω) ⊞₂ y partnerInput) (x E₀ ⊞₂ y partnerInput) ≤ δ) : ApproxLe δ x y := by
  intro E E' hE
  obtain ⟨g, hg, hg'⟩ := conj_pair h₀.1 hE.1 (same_law_of_nondegenerate h₀ hE)
  subst hg hg'
  have e1 : x (fun ω => rename2 g E₀ ω + rename2 g partnerInput ω) = g • x (fun ω => E₀ ω + partnerInput ω) := by
    rw [hx g _ (nondegenerate_pair_add_left h₀)]
    rfl
  rw [e1, ← hx g E₀ (nondegenerate_fst_of_pair h₀), ← hy g partnerInput (nondegenerate_snd_of_pair h₀)]
  simp only [EquivariantModel.smul_eq_actOn, ← EquivariantModel.actOn_add, (W.isometry_actOn g).dist_eq]
  exact hd

end ZetaTheory.Full2.NondegeneratePair
