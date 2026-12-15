import RationalAbc.LocalEstimate.SectionQuery
import RationalAbc.LocalEstimate.InterpolationExceptions

/-!
# Distance and cut degree at a moving query

P.M04019:148–166 applies the normalized interpolation estimates to the
point (−s,1). Here the reduction of y is compared to the interpolation
of the residue inputs u. The same rational jet controls both this
distance and the degree of its steps. To use the degree conclusion for
y one still has to identify those steps' degrees with the ones for y.

Exchange, stability and field realization use the same operation I.
We separately assume the node distances and the image-loss bound.
The row adds at most (kρ)² log(max s 1) for its entries and 64(kρ)²
for its dimensions. The normalization adds J⁵ to the exception budget.
-/

noncomputable section
open scoped NNReal ENNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems RationalAbcReading.Lifts Preliminary Preliminary.Exchange Preliminary.Selection
open Preliminary.ResidueSampling Preliminary.Selection.IntegerFrame

variable {A : ArithmeticData} {n k ρ Q b C : ℕ} {S : SizeWitness A n}
  {L : Levels.Geometry A} {σ : Type} [Fintype σ] [DecidableEq σ]
  {α γ : σ} {a : σ × Fin n → ℝ≥0} {Z : σ → A.Ω → ℤ} {J t d p : ℝ}
  {G : ValuedSpace.{0} ℚ} {D : DegreeData G}

theorem at_query (pre : Preconditions S b C J t Q) (cost : 90 ≤ S.c₀)
    (exp : fromArithmetic A = Coordinates.experiment)
    (model : Levels.LocalModel L) [∀ P, MetricSpace (A.Fibre P)]
    [∀ P, MetricCone (A.Fibre P)] [∀ P, HadamardSpace (A.Fibre P)]
    (cone : ∀ P, ConeOperations (model.fibre P)) (I : ∀ P, Interpolation (model.fibre P))
    (hk : k = Q ^ 122) (hρ : ρ = ⌊t ^ (b + 16)⌋₊) (hd : d ≤ J ^ (5 / 4 : ℝ))
    (ne : α ≠ γ) (ha : ∑ i, (a i : ℝ) ≤ (Q : ℝ) ^ 28)
    (hint : interlaced (fun j => a (α, j)) (fun j => a (γ, j)))
    (exchange : ∀ P ∈ S.primes, ∀ err, A.exchange P (S.ζ P) S.κ α γ a k err →
      IndexedExchange (I P) (S.ζ P) S.κ α γ a k err)
    (N : Fin k → ℤ) (inj : Function.Injective N) (bound : ∀ v, |N v| ≤ k)
    (s : ℕ) (off : ∀ v, -(s : ℤ) ≠ N v)
    (height : Real.log ((max s 1 : ℕ) : ℝ) ≤ J ^ (3 / 2 : ℝ))
    (u : ∀ P, Fin k → A.Fibre P) (y : A.Global)
    (nodes : S.exceptAtMost (J ^ 6) fun P => ∀ v E,
      A.coupled ((P : ℕ) ^ n) (undo Z α γ (-N v)) E p →
        A.distance P (u P v) (S.ζ P E a) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60)
    (stable : ∀ P ∈ S.primes, Function.Injective (fun v => (N v : ZMod (P : ℕ))) →
      ∀ z : Fin k → A.Fibre P,
      A.distance P ((I P).indexed (fun v => (N v : ZMod (P : ℕ))) (u P) ((-(s : ℤ) : ℤ) : ZMod (P : ℕ)))
        ((I P).indexed (fun v => (N v : ZMod (P : ℕ))) z ((-(s : ℤ) : ℤ) : ZMod (P : ℕ))) ≤
          ∑ v, A.distance P (u P v) (z v))
    (law : D.Laws) (prod : D.Products) (E₀ : AffineJet G N ρ (-(s : ℤ)))
    (adm : ∀ i a, D.admissible ((E₀.z (N i : ℚ)).step a))
    (same : ∀ i, D.nodeDegree (E₀.z (N i : ℚ)) = d)
    (F : Nat.Primes → Type) [∀ P, Field (F P)] [∀ P, CharP (F P) (P : ℕ)]
    (V : ∀ P, ValuedSpace.{0} (F P)) (red : ∀ P, FieldReduction G (V P))
    (realize : ∀ P ∈ S.primes, Function.Injective (fun v => (N v : ZMod (P : ℕ))) →
      (∀ v, ((-(s : ℤ) - N v : ℤ) : ZMod (P : ℕ)) ≠ 0) →
      ∃ (E : AffineJet (V P) N ρ (-(s : ℤ))) (w : LatticeFiltration ((V P).Sub Unit)),
        (∀ i a, (red P).red Unit ((E₀.z (N i : ℚ)).step a) = (E.z (N i : F P)).step a) ∧
        (∀ a, (red P).red Unit (E₀.x.step a) = w.step a) ∧ A.distance P (A.reduce P y)
          ((I P).indexed (fun v => (N v : ZMod (P : ℕ))) (u P) ((-(s : ℤ) : ℤ) : ZMod (P : ℕ))) =
            dist w E.x)
    (comparison : ∀ P ∈ S.primes, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (r : Matrix κ ι ℤ) (B : G.Sub ι),
      (V P).rel ((red P).red _ (B.map (r.map (Int.castRingHom ℚ))))
        (((red P).red _ B).map (r.map (Int.castRingHom (F P)))) ≤ D.loss r B P) :
    (∀ c : ℤ, -D.degree (E₀.x.step c) ≤ J ^ 2) ∧
      CloseOn S (undo Z α γ s) a (L.scale (k : ℝ≥0)⁻¹ y)
        ((S.lam : ℝ) / (Q : ℝ) ^ 60 + 1 + S.lam * √((n : ℝ) / k)) p (J ^ 6 + J ^ 5) := by
  have pos : 0 < k := by rw [hk]; exact pow_pos (by have := pre.large; omega) _
  let distance := fun P => A.distance P (A.reduce P y)
    ((I P).indexed (fun v => (N v : ZMod (P : ℕ))) (u P) ((-(s : ℤ) : ℤ) : ZMod (P : ℕ)))
  have good := good_of_degree law prod S cost pos N inj bound s off E₀ adm same
    distance F V red realize comparison
  have raw := raw_comparison (Z := Z) (p := p) (m := J ^ 6) exp model cone I pre.positive pos ne hint exchange
    N s u y ρ k d (Real.log ((max s 1 : ℕ) : ℝ)) nodes good stable
  have one : (1 : ℝ) ≤ Q := by exact_mod_cast (by have := pre.large; omega : 1 ≤ Q)
  have qt : ∀ i : ℕ, i ≤ 200 → (Q : ℝ) ^ i ≤ t :=
    fun i hi => (pow_le_pow_right₀ one hi).trans pre.power
  have ht : 1 ≤ t := (one_le_pow₀ one).trans pre.power
  have kle : (k : ℝ) ≤ t := by rw [hk, Nat.cast_pow]; exact qt 122 (by decide)
  have small : ∑ i, (a i : ℝ) ≤ t ^ 3 :=
    ha.trans ((qt 28 (by decide)).trans (le_self_pow₀ ht (by decide)))
  have radius : (ρ : ℝ) ≤ t ^ (b + 16) := by rw [hρ]; exact Nat.floor_le (by positivity)
  obtain ⟨_, cap, _, close⟩ := normalized_budget
    (y := y) (H := k) (e := (S.lam : ℝ) / (Q : ℝ) ^ 60) (m := J ^ 6)
    pre.num pre.scale L small hint ⟨pos, kle.trans (le_self_pow₀ ht (by decide))⟩
    (kle.trans (le_self_pow₀ ht (by decide))) radius hd height raw
  refine ⟨E₀.query_degree law prod S cost pos bound ?_ ?_ adm same
    (Real.log_natCast_nonneg _) ?_ cap, close⟩
  · exact fun i j h => inj ((Int.cast_inj (α := ℚ)).mp h)
  · exact fun v eq => off v (by exact_mod_cast eq)
  · have top : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.exp_log (by linarith : (0 : ℝ) < ((max s 1 : ℕ) : ℝ)),
      Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast le_max_left s 1

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
