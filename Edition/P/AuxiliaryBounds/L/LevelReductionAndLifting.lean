/- Reading edition
Defines the reduction homomorphism ℤ/pⁿ → ℤ/pʲ and proves that lifting level functions
along it preserves nondegeneracy, equivariance, order relations, shift identities and
partition bounds.
-/

module

public import P.AuxiliaryBounds.S.SurjectiveHomStabilizerProjection

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (reduce_eq_castHom reduce_eq_iff_pow_dvd_sub shift_eq_of_le_partition)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FiniteBound
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {i j n : ℕ}

def reduceHom (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (reduce2 p j) (reduce_add h)

theorem reduce_hom_surjective (h : j ≤ n) : Function.Surjective (reduceHom (p := p) h) := fun y =>
  (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))) y).imp
    fun x hx => (reduce_eq_castHom h x).trans hx

theorem reduce_hom_eq_zero_iff_pow_dvd (h : j ≤ n) (x : ZMod (p ^ n)) :
    reduceHom h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (reduceHom (p := p) h)]; exact (reduce_eq_iff_pow_dvd_sub h x 0).trans (by rw [sub_zero])

theorem reduce_nat_cast2 (h : j ≤ n) (m : ℕ) : reduce2 p j (m : ZMod (p ^ n)) = m := by
  rw [reduce_eq_castHom h, map_natCast]

variable {E E' : SampleDomain → ZMod (p ^ n)}

theorem nondegenerate_reduce_of_le (h : j ≤ n) (hE : Uniform2 E) : Uniform2 (reduce2 p j ∘ E) := hE.comp (balanced_reduce h)

theorem nondegenerate_pair_reduce (h : i ≤ n) (h' : j ≤ n) (hE : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 (reduce2 p i ∘ E) (reduce2 p j ∘ E')) := by
  obtain ⟨h1, h2, h3⟩ := nondegenerate_pair_iff.1 hE
  exact nondegenerate_pair_iff.2 ⟨h1.comp (balanced_reduce h), h2.comp (balanced_reduce h'),
    h3.mono (fun _ _ e => congrArg (reduce2 p i) e) fun _ _ e => congrArg (reduce2 p j) e⟩

theorem reduce_comp_add (h : j ≤ n) (E E' : SampleDomain → ZMod (p ^ n)) :
    (reduce2 p j ∘ fun ω => E ω + E' ω) = fun ω => (reduce2 p j ∘ E) ω + (reduce2 p j ∘ E') ω :=
  funext fun _ => reduce_add h _ _

theorem reduce_comp_add_prime_mul (h : j ≤ n) (E E' : SampleDomain → ZMod (p ^ n)) :
    (reduce2 p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (reduce2 p j ∘ E) ω + (p : ZMod (p ^ j)) * (reduce2 p j ∘ E') ω := by
  funext ω; simp [reduce_add h, reduce_mul h, reduce_nat_cast2 h]

variable {x y : DigitFamily W j}

theorem up_up (h : i ≤ j) (h' : j ≤ n) (x : DigitFamily W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => reduce_reduce h h' _)

theorem up_eq_of_pow_dvd_sub (h : j ≤ n) (x : DigitFamily W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) :
    x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (reduce_eq_iff_pow_dvd_sub h _ _).2 (e ω))

theorem equivariant_polar_family_up (h : j ≤ n) (hx : EquivariantPolarFamily x) : EquivariantPolarFamily (x.up n) :=
  ⟨hx.eqv.comp (balanced_reduce h), fun _ hE => hx.outputNode _ (nondegenerate_reduce_of_le h hE)⟩

theorem up_le_up (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  simp only [DigitFamily.up]; rw [reduce_comp_add h]; exact le _ _ (nondegenerate_pair_reduce h h hE)

theorem up_unit_mul_eq (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, Uniform2 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := isUnit_reduce h β.isUnit
  simp only [DigitFamily.up]; rw [← hx u _ (nondegenerate_reduce_of_le h hE)]
  exact congrArg x (funext fun _ => by simp [reduce_mul h, hu])

theorem up_prime_shift_invariant (h : j ≤ n)
    (hx : ∀ L L', Uniform2 (pair2 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : Uniform2 (pair2 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  simp only [DigitFamily.up]; rw [reduce_comp_add_prime_mul h]; exact hx _ _ (nondegenerate_pair_reduce h h hE)

theorem shifted_step_up (h : j ≤ n) (x y : DigitFamily W j) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) :
    component2 (x.up n) (y.up n) E₁ E₂ = component2 x y (reduce2 p j ∘ E₁) (reduce2 p j ∘ E₂) := by
  funext s
  cases s <;> simp only [component2, projectiveForm, projectiveCompanion, DigitFamily.up]
  congr 2; funext ω; simp only [Function.comp_apply, reduce_add h, reduce_mul h, reduce_nat_cast2 h]

variable [W.IsDense]

theorem up_le_smul_partition_element (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • partitionValue W E) :
    Le (x.up n) fun E => ϱ • partitionValue W E := fun E E' hE => by
  obtain ⟨h1, -, h3⟩ := nondegenerate_pair_iff.1 hE
  simp only [DigitFamily.up]; rw [reduce_comp_add h]
  exact shift_eq_of_le_partition hx le (h1.comp (balanced_reduce h))
    (h3.mono (fun _ _ e => congrArg (reduce2 p j) e) fun _ _ e => e) (reduce2 p j)

theorem up_le_partition_element (h : j ≤ n) (hx : Eqv x) (le : Le x (partitionValue W)) : Le (x.up n) (partitionValue W) := by
  simpa using up_le_smul_partition_element h hx (ϱ := 1) (by simpa using le)

theorem meet_up (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : Uniform2 E) :
    meet2 W c (y.up n) E = meet2 W c y (reduce2 p j ∘ E) :=
  meet_comp_surjective (φ := reduceHom h) (reduce_hom_surjective h) hy c hE

theorem stabilizer_proj_shift_eq_prepend_digit_up {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j}
    (hG : Good D η l j G) (hn : j + 1 ≤ n) {c ϱ : ℝ≥0} (hGammaLe10 : c ≤ ϱ) (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E (c • partitionValue W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (prependDigit G).up n E := by
  have hj := Nat.le_of_succ_le hn
  refine (stabilizer_proj_eq_of_maps_kernel_onto (φ := reduceHom hn) (reduce_hom_surjective hn) (χ := reduceHom hj)
    (reduce_hom_surjective hj) (μ := AddMonoidHom.mulLeft (p : ZMod (p ^ n)))
    (fun x hx => (reduce_hom_eq_zero_iff_pow_dvd hn _).2 ?_) (fun y hy => ?_) hE c
    ((hG.symmetric2.eqv.smul ϱ).perm_apply_eq_of_fixes_torsion (nondegenerate_reduce_of_le hj hE.snd))).trans ?_
  · rw [pow_succ']; exact mul_dvd_mul_left _ ((reduce_hom_eq_zero_iff_pow_dvd hj x).1 hx)
  · obtain ⟨k, hk⟩ := (reduce_hom_eq_zero_iff_pow_dvd hn y).1 hy
    exact ⟨_ * k, (reduce_hom_eq_zero_iff_pow_dvd hj _).2 (dvd_mul_right _ _), by simp [hk, pow_succ', mul_assoc]⟩
  · convert hG.stabilizer_proj_shift_eq_smul_prepend_digit h hGammaLe10 (nondegenerate_pair_reduce hn hj hE) using 5
    · rfl
    · funext ω
      show reduce2 p (j + 1) (E ω + (p : ZMod (p ^ n)) * E' ω) = _
      rw [Function.comp_apply, Function.comp_apply, ← reduce_reduce (Nat.le_succ j) hn (E' ω), up_reduce_eq_mul,
        reduce_add hn, reduce_mul hn, reduce_nat_cast2 hn]
    · rfl

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FiniteBound
