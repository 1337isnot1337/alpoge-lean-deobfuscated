/- Reading edition
Shows that reduction modulo smaller prime powers preserves nondegeneracy and that lifting
level functions preserves symmetry, shift invariance, partition bounds, and projection
identities.
-/

module

public import P.PrimeCoordinates.S.StabilizerProjectionThroughQuotients

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RowInterpolation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {i j n : ℕ}

def reduceAddHom (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (reduce2 p j) (reduce_add h)
theorem reduceAddHom_surjective (h : j ≤ n) : Function.Surjective (reduceAddHom (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (reduce_eq_castHom h x).trans hx
theorem reduceAddHom_eq_zero_iff_pow_dvd (h : j ≤ n) (x : ZMod (p ^ n)) : reduceAddHom h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (reduceAddHom h), ← sub_zero x, ← reduce_eq_iff_pow_dvd_sub h, sub_zero]
  rfl
theorem reduce_natCast (h : j ≤ n) (m : ℕ) : reduce2 p j (m : ZMod (p ^ n)) = m := by rw [reduce_eq_castHom h, map_natCast]

variable {E E' : SampleDomain → ZMod (p ^ n)}
theorem nondegenerate_reduce (h : j ≤ n) (hE : Uniform2 E) : Uniform2 (reduce2 p j ∘ E) := hE.comp (balanced_reduce h)
theorem nondegenerate_pair_reduce (h : i ≤ n) (h' : j ≤ n) (hE : Uniform2 (pair2 E E')) : Uniform2 (pair2 (reduce2 p i ∘ E) (reduce2 p j ∘ E')) :=
  nondegenerate_pair_iff.2 ⟨nondegenerate_reduce h hE.toPaired, nondegenerate_reduce h' hE.snd,
    hE.linear_independent_of_cover.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem reduce_comp_add (h : j ≤ n) (E E' : SampleDomain → ZMod (p ^ n)) :
    (reduce2 p j ∘ fun ω => E ω + E' ω) = fun ω => (reduce2 p j ∘ E) ω + (reduce2 p j ∘ E') ω := funext fun _ => reduce_add h _ _
theorem reduce_comp_add_prime_mul (h : j ≤ n) (E E' : SampleDomain → ZMod (p ^ n)) :
    (reduce2 p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (reduce2 p j ∘ E) ω + (p : ZMod (p ^ j)) * (reduce2 p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, reduce_add h, reduce_mul h, reduce_natCast h]

variable {x y : LevelFunction W j}
theorem up_up (h : i ≤ j) (h' : j ≤ n) (x : LevelFunction W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => reduce_reduce h h' _)
theorem up_eq_of_pow_dvd_sub (h : j ≤ n) (x : LevelFunction W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (reduce_eq_iff_pow_dvd_sub h _ _).2 (e ω))
theorem symmetric_up2 (h : j ≤ n) (hx : EquivariantPolarFamily x) : EquivariantPolarFamily (x.up n) :=
  ⟨hx.eqv.comp (balanced_reduce h), fun _ hE => hx.outputNode _ (nondegenerate_reduce h hE)⟩
theorem raise_exponent (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [LevelFunction.up, reduce_comp_add h]
  exact le _ _ (nondegenerate_pair_reduce h h hE)
theorem up_unit_invariant (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, Uniform2 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := isUnit_reduce h β.isUnit
  simpa only [LevelFunction.up, Function.comp_def, reduce_mul h, hβ] using hx β' _ (nondegenerate_reduce h hE)
theorem up_prime_shift_invariant (h : j ≤ n)
    (hx : ∀ L L', Uniform2 (pair2 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : Uniform2 (pair2 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [LevelFunction.up, reduce_comp_add_prime_mul h]
  exact hx _ _ (nondegenerate_pair_reduce h h hE)
theorem shiftedStep_up (h : j ≤ n) (x y : LevelFunction W j) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) :
    component2 (x.up n) (y.up n) E₁ E₂ = component2 x y (reduce2 p j ∘ E₁) (reduce2 p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [projectiveForm, Function.comp_apply, reduce_add h, reduce_mul h, reduce_natCast h]

variable [W.IsDense]
theorem up_le_smul_partition (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • partitionValue W E) :
    Le (x.up n) fun E => ϱ • partitionValue W E := fun E E' hE => by
  rw [LevelFunction.up, reduce_comp_add h]
  exact shift_eq_of_le_partition hx le (nondegenerate_reduce h hE.toPaired) (hE.linear_independent_of_cover.mono (fun _ _ => congrArg _) fun _ _ e => e) (reduce2 p j)
theorem up_le_partition (h : j ≤ n) (hx : Eqv x) (le : Le x (partitionValue W)) : Le (x.up n) (partitionValue W) := by
  simpa only [one_smul] using up_le_smul_partition h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem scaled_operator_up (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : Uniform2 E) :
    meet2 W c (y.up n) E = meet2 W c y (reduce2 p j ∘ E) :=
  scaled_operator_comp_surjective (reduceAddHom_surjective h) hy c hE
theorem stabilizerProj_eq_smul_prepend_up {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (hRhoBound : c ≤ ϱ) (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E (c • partitionValue W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (prependDigit G).up n E := by
  have hj := j.le_succ.trans hn
  have u := nondegenerate_pair_reduce hn hj hE
  have maps : ∀ x, reduceAddHom hj x = 0 → reduceAddHom hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [reduceAddHom_eq_zero_iff_pow_dvd] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have jet_block_map_eq_top : ∀ y, reduceAddHom hn y = 0 → ∃ x, reduceAddHom hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (reduceAddHom_eq_zero_iff_pow_dvd hn y).1 hy
      exact ⟨p ^ j * t, (reduceAddHom_eq_zero_iff_pow_dvd hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : Invariant2 (reduceAddHom hj ∘ E') (ϱ • G.up n E') := (stabilizer_fixed_closed_subcone _).1.smul ϱ _ (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion u.snd)
  have low : (fun ω => reduceAddHom hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (reduce2 p (j + 1) ∘ E) ω + up p j ((reduce2 p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← reduce_reduce j.le_succ hn, up_reduce_eq_mul]
    exact congrFun (reduce_comp_add_prime_mul hn E E') ω
  have drop := stabilizerProj_quotient_shift (reduceAddHom_surjective hn) (reduceAddHom_surjective hj) maps jet_block_map_eq_top hE c fix
  rw [low] at drop
  exact drop.trans (hG.scaled_shift_eq_successor h hRhoBound u)

end AuxiliaryTheory.PrimeCoordinates.RowInterpolation
