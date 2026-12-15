import RationalAbc.ExchangeLaw
import RationalAbc.SingleExchange
import RationalAbc.Lifts.NormalizedAverageDistance

/-!
# From the exchange pairing to distance after interpolation

Project 11, P.M34718:13–79 and P.M55885:13–31,49–53. Work directly
with residue labels. At the path point (−m,1), take the interpolation
argument s = −m and row multipliers (β,χ) = (1,−m), reduced as needed.

The exchange law compares the exact interpolant with the updated family
by a pairing. Replacing each input introduces at most e₀ of error at
each of k nodes. The Lipschitz estimate for indexed interpolation
(P.M84051:102–105) is a hypothesis here.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open Preliminary Preliminary.Exchange Preliminary.Selection

/-- P.M55885:13–31. The exact interpolant is h, its approximation is u
and z is the target. Normalizing by k turns the pairing deficit into a
square-root error. -/
theorem pairing_distance {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]
    {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : coneNorm h ≤ k * r) (hz : coneNorm z = r)
    (pair : k * r ^ 2 - e ≤ coneInner h z) (near : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ coneInner u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ coneNorm_nonneg z
  constructor
  · have gap := NormalizedAverageDistance.coneInner_sub_le_norm_mul_dist z h u
    rw [coneInner_comm z h, coneInner_comm z u, hz, dist_comm] at gap
    linarith [mul_le_mul_of_nonneg_left near hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans
      (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [MetricCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right near pos.le
    · have norm : (coneNorm h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (coneNorm_nonneg h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ coneInner h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [MetricCone.dist_sq_eq, coneNorm_smul, coneInner_smul_left, hz, NNReal.coe_inv,
        NNReal.coe_natCast, inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

variable {A : ArithmeticData} {P : Nat.Primes} {G : Exchange.Geometry A P} {k n : ℕ}

/-- P.M84051:102–105, norm bound. Apply I.norm_le. Values of the
extension away from the nodes drop out of the sum over their image. -/
theorem indexed_norm (I : Interpolation G) {N : Fin k → ZMod (P : ℕ)}
    (inj : Function.Injective N) (z : Fin k → A.Fibre P) (s : ZMod (P : ℕ)) :
    G.norm (I.indexed N z s) ≤ ∑ v, G.norm (z v) := by
  let f := Function.extend N z (fun _ => I.indexed N z s)
  have eq : (fun i => f (N i)) = z := funext (fun i => inj.extend_apply _ _ i)
  rw [← show I.indexed N (fun i => f (N i)) s = I.indexed N z s by rw [eq],
    I.indexed_eq inj]
  refine (I.norm_le _ _ _).trans_eq ?_
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => congrArg G.norm (congrFun eq i)

variable [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)]
  {σ : Type} [Fintype σ] [DecidableEq σ]
  {ζ : ResidueFamily A.Ω (A.Fibre P) P n} {κ κ₁ : ℝ} {lam : ℝ≥0}

-- P.M55885:49–53. Uniform label systems give equal norms by the Gram identity.
theorem norm_uniform (I : Interpolation G) (cone : ConeOperations G) (rules : FamilyRules G ζ κ κ₁ lam)
    {E E' : σ → A.Ω → ZMod ((P : ℕ) ^ n)}
    (hE : A.uniform fun ω δ => E δ ω) (hE' : A.uniform fun ω δ => E' δ ω)
    (a : σ × Fin n → ℝ≥0) : G.norm (ζ E a) = G.norm (ζ E' a) := by
  rw [← sq_eq_sq₀ (cone.norm_nonneg _) (cone.norm_nonneg _),
    ← I.norm_square, ← I.norm_square, rules.gram E a a hE, rules.gram E' a a hE']

/-- P.M34718:24–79. The two residue coordinates χ, β satisfy sβ = χ
after reducing to the prime field. The errors come from approximating
the input nodes, the interpolation output and the exchange pairing. -/
theorem indexed_estimate [HadamardSpace (A.Fibre P)] (cone : ConeOperations G)
    (post : LocalComposition A) (I : Interpolation G) (rules : FamilyRules G ζ κ κ₁ lam)
    {α γ : σ} (ne : α ≠ γ) {a : σ × Fin n → ℝ≥0} {e e₀ b : ℝ}
    (exchange : IndexedExchange I ζ κ α γ a k e) (hk : 0 < k)
    {E : σ → A.Ω → ZMod ((P : ℕ) ^ n)} (hE : A.uniform fun ω δ => E δ ω)
    (N : Fin k → ZMod ((P : ℕ) ^ n)) (β χ : ZMod ((P : ℕ) ^ n)) (s : ZMod (P : ℕ))
    (inj : Function.Injective (fun v => residue P (N v))) (unit : IsUnit β)
    (atPoint : s * residue P β = residue P χ)
    (u : Fin k → A.Fibre P) (x : A.Fibre P)
    (node : ∀ v, A.distance P (u v)
      (ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) ≤ e₀)
    (output : A.distance P x (I.indexed (fun v => residue P (N v)) u s) ≤ b)
    (stable : ∀ z : Fin k → A.Fibre P,
      A.distance P (I.indexed (fun v => residue P (N v)) u s)
        (I.indexed (fun v => residue P (N v)) z s) ≤ ∑ v, A.distance P (u v) (z v)) :
    let target := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
    let r := G.norm (ζ E a)
    let δ := k * e₀ + b
    let μ := weightedMoment n κ (fun j => a (α, j)) - weightedMoment n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ G.inner x target ∧
      A.distance P (G.scale (k : ℝ≥0)⁻¹ x) target ≤ δ / k + √(2 * μ / k) ∧
      G.norm x ≤ k * r + δ := by
  dsimp only
  let z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  let h := I.indexed (fun v => residue P (N v)) z s
  let target := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have equal (v) : G.norm (z v) = G.norm (ζ E a) := by
    apply norm_uniform I cone rules _ hE
    simpa only [one_mul] using uniform_update post hE ne isUnit_one (N v)
  have norm : G.norm h ≤ k * G.norm (ζ E a) := (indexed_norm I inj z s).trans_eq (by simp [equal])
  have norm_target : G.norm target = G.norm (ζ E a) :=
    norm_uniform I cone rules (uniform_update post hE ne unit χ) hE a
  have sum : ∑ v, A.distance P (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => node v).trans_eq (by simp)
  have near : dist x h ≤ k * e₀ + b := by
    have bound := (stable z).trans sum
    rw [cone.distance_eq] at bound output
    exact (dist_triangle x (I.indexed (fun v => residue P (N v)) u s) h).trans
      ((add_le_add output bound).trans_eq (add_comm _ _))
  have pair := exchange E N β χ s hE inj unit atPoint
  rw [sub_sub] at pair
  rw [cone.norm_eq h] at norm
  rw [cone.norm_eq target] at norm_target
  rw [cone.inner_eq] at pair
  have estimate := pairing_distance hk norm norm_target pair near
  rw [cone.inner_eq, cone.distance_eq, cone.scale_eq, cone.norm_eq x]
  refine ⟨estimate.1, estimate.2, ?_⟩
  change dist x 0 ≤ _
  exact (dist_triangle x h 0).trans ((add_le_add near norm).trans_eq (add_comm _ _))

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
