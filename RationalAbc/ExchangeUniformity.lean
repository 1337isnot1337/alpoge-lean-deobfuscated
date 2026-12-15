import RationalAbc.SingleExchange
import RationalAbc.FrameSamples
import Mathlib.GroupTheory.Index

/-!
# Taking two rows of a uniform tuple

Two distinct evaluations give a surjective homomorphism to the product.
Every fibre therefore has the same cardinality. A local uniform map hits
each fibre with probability equal to its fraction of the domain.

Reading edition of Alpöge–Anonymous–Claude, project 11. We use only the
finite observation and postcomposition laws of the sampling experiment.
-/

open MeasureTheory
noncomputable section

namespace RationalAbcReading.Preliminary

namespace ResidueSampling

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

-- Project 11 · P.M63189 · lines 57–66
-- Project 11 · P.M17797 · lines 172–176
-- Count the event on the finite observation space, one fibre at a time.
open Classical in
private theorem probability_preimage {X : Type} [Fintype X] (f : X → Γ) (B : Γ → Prop) :
    FiniteLaw.probability (fun x => B (f x)) =
      ∑ c ∈ Finset.univ.filter B, FiniteLaw.probability (fun x => f x = c) := by
  unfold FiniteLaw.probability
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter B)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩),
    Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun e => ⟨e.symm ▸ (Finset.mem_filter.mp hc).2, e⟩⟩

namespace Experiment.Laws

variable {D : Experiment} [MeasurableSpace D.Ω] {μ : Measure D.Ω} (S : D.Laws μ)

include S

-- Project 11 · P.M17797 · lines 187–189
/-- A uniform map assigns the counting fraction to every event. -/
theorem uniform_event {E : D.Ω → Γ} (hE : D.uniform E) (B : Γ → Prop) :
    D.probability (fun ω => B (E ω)) = FiniteLaw.probability B := by
  classical
  obtain ⟨X, inst, read, f, _, _, law, hf, _⟩ := S.joint hE.1 hE.1
  let _ : Fintype X := inst
  subst E
  have mass (c : Γ) : FiniteLaw.probability (fun x => f x = c) = 1 / Fintype.card Γ :=
    (law (fun x => f x = c)).symm.trans (hE.2 c)
  change D.probability (fun ω => B (f (read ω))) = _
  rw [law (fun x => B (f x)), probability_preimage]
  simp only [mass, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rfl

-- Project 11 · P.M74183 · lines 21–27
-- Project 11 · P.M74183 · lines 34–40
/-- A surjective additive map sends the uniform law to the uniform law. -/
theorem uniform_addHom [AddCommGroup Γ] [AddCommGroup Δ] {E : D.Ω → Γ}
    (hE : D.uniform E) (f : Γ →+ Δ) (hf : Function.Surjective f) : D.uniform (f ∘ E) := by
  classical
  refine ⟨S.post hE.1 f, fun c => (S.uniform_event hE (f · = c)).trans ?_⟩
  have count : Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
      Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  rw [FiniteLaw.probability, div_eq_div_iff hΓ hΔ, one_mul, ← count, Nat.cast_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

-- Project 11 · P.M54853 · lines 30–32
/-- Set every row to the desired second entry, then change the first row.
Distinctness ensures this update leaves the second entry alone. -/
theorem uniform_pair {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    {R : Type} [AddCommGroup R] [Fintype R] {E : σ → D.Ω → R}
    (hE : D.uniform fun ω δ => E δ ω) (hne : α ≠ γ) :
    D.uniform fun ω => (E α ω, E γ ω) :=
  S.uniform_addHom hE ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨Function.update (fun _ => x.2) α x.1, by simp [Function.update_of_ne hne.symm]⟩

end Experiment.Laws

end ResidueSampling

namespace Exchange

open ResidueSampling RationalAbcReading.Lifts

variable {A : ArithmeticData}

/-- Transfer the projection theorem to the arithmetic data by identifying
the experiment. The cone and the level system play no role in this step. -/
theorem pairMarginalUniform_of_coordinates (h : fromArithmetic A = Coordinates.experiment) :
    PairMarginalUniform A := by
  change ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {R : Type} [CommRing R] [Fintype R]
    {E : σ → (fromArithmetic A).Ω → R}, (fromArithmetic A).uniform (fun ω δ => E δ ω) →
      α ≠ γ → (fromArithmetic A).uniform fun ω => (E α ω, E γ ω)
  rw [h]
  intro σ _ _ α γ R _ _ E hE hne
  exact Coordinates.laws.uniform_pair hE hne

variable {P : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A P}
  (I : Interpolation G) (U : LevelSystem G n η Λ)
  [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]

/-- The sampling laws already used for integer residues also suffice
for both probability inputs to the single exchange. -/
theorem single_exchange_of_sampling_laws [MeasurableSpace A.Ω] {μ : Measure A.Ω}
    (S : SamplingLaws A μ) (cone : ConeOperations G) (test : InterpolationTest I)
    (fibre : FibreInterpolationIdentity I U) : SingleExchange I U := by
  refine single_exchange_of_hadamard ?_ I U cone test ?_ fibre
  · intro Γ _ E f hE
    exact S.post hE f
  · intro σ _ _ α γ R _ _ E hE hne
    exact S.uniform_pair hE hne

/-- On the coordinate experiment only the geometric and interpolation
inputs remain, in addition to the data of the level system. -/
theorem single_exchange_of_coordinates (h : fromArithmetic A = Coordinates.experiment)
    (cone : ConeOperations G) (test : InterpolationTest I)
    (fibre : FibreInterpolationIdentity I U) : SingleExchange I U :=
  single_exchange_of_hadamard (Selection.localComposition_of_coordinates h) I U cone test
    (pairMarginalUniform_of_coordinates h) fibre

-- Project 11 · P.M54853 · lines 75–77
-- Project 11 · P.M54853 · lines 100–101
/-- The `uniform_shear` field of `Interpolation` only needs postcomposition.
The multiplier of the updated row is one, a unit over any residue ring. -/
theorem uniform_shear_of_localComposition {p : ℕ} [NeZero p] (hlocal : Selection.LocalComposition A)
    {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → A.Ω → ZMod (p ^ n)} {α γ : σ}
    (hE : A.uniform fun ω δ => E δ ω) (hne : α ≠ γ) (s : ZMod p) :
    A.uniform fun ω δ => shear p n E α γ s δ ω := by
  have h := uniform_update hlocal hE hne isUnit_one (s.val : ZMod (p ^ n))
  simp only [one_mul] at h
  exact h

end Exchange

end RationalAbcReading.Preliminary
