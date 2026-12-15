import RationalAbc.LocalEstimate.SectionLevels
import RationalAbc.LocalEstimate.SectionHermite
import RationalAbc.LocalEstimate.SectionNullity
import RationalAbc.LocalEstimate.SectionProducts
import RationalAbc.LocalEstimate.SectionMoments
import RationalAbc.LocalEstimate.ReductionCost

/-!
# The distance part of good reduction for affine jets

Project 11, P.M35098:89–110 and P.M70770:42–105, at (−s,1).
The graph penalty at order j+1 pays for the relative value of the
level kρ−j. Equality of first moments turns this one-sided estimate
into a distance bound. The weighted estimate for the penalties then
controls the number of exceptional primes.

Each jet description gives a filtration whose steps read off the
coefficient spaces. Distinct nodes give terminal surjectivity, and
division at an off-node query computes the dimension jumps. The
hypotheses price, D, realize and C supply the graph bounds, reduction
laws, output identifications and section costs for good_of_jets.
-/

noncomputable section
open scoped ENNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.ValuedSpace Preliminary Preliminary.Selection
open Preliminary.Exchange.ProjectiveInterpolation

variable {k ρ H : ℕ} {N : Fin k → ℤ} {q : ℤ}
  {K : Type} [Field K] {M : ValuedSpace.{0} K} {G : ValuedSpace.{0} ℚ}

/-- The finite node data and the step formula at q. -/
structure AffineJet (M : ValuedSpace.{0} K) (N : Fin k → ℤ) (ρ : ℕ) (q : ℤ) where
  nodes : Finset (OnePoint K)
  z : OnePoint K → LatticeFiltration (M.Sub Unit)
  x : LatticeFiltration (M.Sub Unit)
  cover : ∀ v, v ∈ nodes ↔ ∃ i, ((N i : K) : OnePoint K) = v
  levels : ∀ i, IntegralLevels (z (N i : K)) ρ
  read : ReadsJet nodes z (q : K) ρ x

theorem AffineJet.count (E : AffineJet M N ρ q)
    (inj : Function.Injective (fun v => (N v : K))) (away : ∀ i, (q : K) ≠ (N i : K))
    (hx : IntegralLevels E.x (k * ρ)) :
    E.x.firstMoment + ((k * ρ : ℕ) : ℝ) * M.totalValue = subspaceLength (cutBox N ρ E.z) := by
  refine moment_eq_box (cutBox N ρ E.z) (fun e => (rows N ρ e).map (Int.castRingHom K))
    ?_ (hermite_onto M N ρ inj) hx (dimension_jump N ρ q inj E.cover E.levels away E.read)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Compare one field reduction. Each assumed bound is on the graph
image, and passing to evaluated sections costs no extra penalty. -/
theorem AffineJet.squared (E : AffineJet M N ρ q) (E₀ : AffineJet G N ρ q)
    (D : FieldReduction G M) (y : LatticeFiltration (M.Sub Unit))
    (inj : Function.Injective (fun v => (N v : K))) (away : ∀ i, (q : K) ≠ (N i : K))
    (source : ∀ i a, D.red Unit ((E₀.z (N i : ℚ)).step a) = (E.z (N i : K)).step a)
    (output : ∀ a, D.red Unit (E₀.x.step a) = y.step a)
    (δ : ℕ → ℝ) (nonneg : ∀ e, 0 ≤ δ e)
    (price : ∀ j < 2 * (k * ρ),
      let g := graphMatrix (rows N ρ (j + 1))
      let B := (⊤ : G.Sub (Fin (j + 1))).blockSum (cutBox N ρ E₀.z)
      M.rel (D.red _ (B.map (g.map (Int.castRingHom ℚ))))
        ((D.red _ B).map (g.map (Int.castRingHom K))) ≤ ENNReal.ofReal (δ (j + 1))) :
    dist y E.x ^ 2 ≤ 4 * ((k * ρ : ℕ) : ℝ) * ∑ j ∈ Finset.range (2 * (k * ρ)), δ (j + 1) := by
  have inj₀ : Function.Injective (fun v => (N v : ℚ)) := by
    intro i i' eq
    have h : N i = N i' := Int.cast_injective (α := ℚ) eq
    exact inj (congrArg (Int.cast : ℤ → K) h)
  have away₀ (i : Fin k) : (q : ℚ) ≠ (N i : ℚ) := by
    intro eq
    exact away i (congrArg (Int.cast : ℤ → K) (Int.cast_injective (α := ℚ) eq))
  have hx := finite_levels inj E.cover E.levels E.read
  have h₀ := finite_levels inj₀ E₀.cover E₀.levels E₀.read
  have hy := D.levels h₀ output
  have box := D.cutBox_eq N ρ E₀.z E.z source
  have mean := D.equal_moments (x := E.x) h₀ hy output (cutBox N ρ E₀.z)
    (E₀.count inj₀ away₀ h₀) (by rw [box]; exact E.count inj away hx)
  refine distance_of_cuts hx hy mean δ ?_
  intro j hj
  exact (reduced_cut D N ρ q inj E.cover E.levels away E.read E₀.cover E₀.levels E₀.read
    box output j ENNReal.ofReal_ne_top (price j hj)).trans_eq (ENNReal.toReal_ofReal (nonneg _))

/-- P.M55885:79–81. Nonvanishing of an integer in the prime field
also gives nonvanishing in a field of the same characteristic. -/
theorem lift_nonzero (P : Nat.Primes) [CharP K (P : ℕ)] {u : ℤ}
    (h : (u : ZMod (P : ℕ)) ≠ 0) : (u : K) ≠ 0 :=
  fun eq => h ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).2
    ((CharP.intCast_eq_zero_iff K (P : ℕ) _).1 eq))

/-- Assume the realizations at primes with distinct nodes and an off-node
test. At every selected prime assume the graph image loss is bounded
by the penalty in the degree estimate. -/
theorem good_of_jets {A : ArithmeticData} {n : ℕ} {d : ℝ}
    (C : SectionCosts k ρ H d) (S : SizeWitness A n) (cost : 90 ≤ S.c₀)
    (N : Fin k → ℤ) (inj : Function.Injective N) (bound : ∀ v, |N v| ≤ H)
    (s : ℕ) (off : ∀ v, -(s : ℤ) ≠ N v)
    (E₀ : AffineJet G N ρ (-(s : ℤ))) (distance : Nat.Primes → ℝ)
    (F : Nat.Primes → Type) [∀ P, Field (F P)] [∀ P, CharP (F P) (P : ℕ)]
    (V : ∀ P, ValuedSpace.{0} (F P)) (D : ∀ P, FieldReduction G (V P))
    (realize : ∀ P ∈ S.primes, Function.Injective (fun v => (N v : ZMod (P : ℕ))) →
      (∀ v, ((-(s : ℤ) - N v : ℤ) : ZMod (P : ℕ)) ≠ 0) →
      ∃ (E : AffineJet (V P) N ρ (-(s : ℤ))) (y : LatticeFiltration ((V P).Sub Unit)),
        (∀ i a, (D P).red Unit ((E₀.z (N i : ℚ)).step a) = (E.z (N i : F P)).step a) ∧
        (∀ a, (D P).red Unit (E₀.x.step a) = y.step a) ∧ distance P = dist y E.x)
    (price : ∀ P ∈ S.primes, ∀ j < 2 * (k * ρ),
      let g := graphMatrix (rows N ρ (j + 1))
      let B := (⊤ : G.Sub (Fin (j + 1))).blockSum (cutBox N ρ E₀.z)
      (V P).rel ((D P).red _ (B.map (g.map (Int.castRingHom ℚ))))
        (((D P).red _ B).map (g.map (Int.castRingHom (F P)))) ≤ ENNReal.ofReal (C.penalty (j + 1) P)) :
    ∀ T : ℝ, 2 * H < S.minPrime → Real.log ((max s 1 : ℕ) : ℝ) + Real.log (H + 1) ≤ T →
      S.exceptAtMost (4 * ((k : ℝ) * ρ) * nodeBudget S k ρ H d / S.η + 2 * ((k : ℝ) + 1) * T)
        fun P => Function.Injective (fun v => (N v : ZMod (P : ℕ))) ∧
          distance P ≤ √(4 * ((k : ℝ) * ρ) * S.η) := by
  refine good_of_errors S ρ d N inj bound s off C.total distance C.total_nonneg (C.weighted S cost) ?_
  intro P hp distinct away
  obtain ⟨E, y, nodes, steps, eq⟩ := realize P hp distinct away
  have distinct' : Function.Injective (fun v => (N v : F P)) := by
    intro i j h
    by_contra ne
    have nz : ((N i - N j : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
      rw [Int.cast_sub]
      exact sub_ne_zero.mpr (distinct.ne ne)
    exact lift_nonzero (K := F P) P nz (by rw [Int.cast_sub]; exact sub_eq_zero.mpr h)
  have away' (v : Fin k) : ((-(s : ℤ) : ℤ) : F P) ≠ (N v : F P) := by
    have nz := lift_nonzero (K := F P) P (away v)
    rwa [Int.cast_sub, sub_ne_zero] at nz
  rw [eq]
  simpa only [total, Nat.cast_mul] using E.squared E₀ (D P) y distinct' away' nodes steps
    (fun e => C.penalty e P) (fun e => C.nonneg e P) (price P hp)

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
