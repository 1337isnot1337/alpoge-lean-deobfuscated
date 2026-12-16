/- Reading edition
For α ≠ γ, unit updates and projection to a pair preserve Uniform2 over finite commutative rings.
Over ZMod (p^n), single shears and double shears with s ≠ t preserve it too. The two tailWeight
orders give 𝒥.comb equalities from original to single shear and from single to double shear.
-/

module

public import P.Auxiliary.P.PrimePowerFiltrationCombinationLaws

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ElementaryShear
open MetricCone PrimeCoordinates Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section Uniform2
variable {R : Type} [CommRing R] [Fintype R] {E : σ → SampleDomain → R}

theorem uniform_update_unit (hE : Uniform2 fun ω δ => E δ ω) (hAlphaNeGamma : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    Uniform2 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne hAlphaNeGamma.symm]
      right_inv := fun y => by simp [update_of_ne hAlphaNeGamma.symm] }
  convert hE.comp (uniform_fibers_equiv e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : SampleDomain → R) => Z ω) E α _ δ

theorem uniform_pair (hE : Uniform2 fun ω δ => E δ ω) (hAlphaNeGamma : α ≠ γ) : Uniform2 fun ω => (E α ω, E γ ω) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne hAlphaNeGamma.symm]⟩)
end Uniform2

section PrimePowers2
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem exists_digit_decomp {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduceModPrime β = reduceModPrime χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem exists_digit_decomp_one (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduceModPrime χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [reduceModPrime, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem is_unit_val_sub_of_ne {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hPNotDvdSub : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 hPNotDvdSub).pow_left)
  simpa using this
end PrimePowers2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)}

def shearValue (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : SampleDomain) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def singleShear (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → SampleDomain → ZMod (p ^ n) :=
  update E α (shearValue E α γ s)
def doubleShear (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → SampleDomain → ZMod (p ^ n) :=
  update (singleShear E α γ s) γ (shearValue E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem shear_eq_update_one_mul (s : ZMod p) : singleShear E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem double_shear_eq_update (hAlphaNeGamma : α ≠ γ) (s t : ZMod p) : doubleShear E α γ s t = update (singleShear E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * singleShear E α γ s γ ω + 1 * singleShear E α γ s α ω := by
  rw [doubleShear]
  congr 1
  funext ω
  simp only [singleShear, shearValue, update_self, update_of_ne hAlphaNeGamma.symm]
  ring

theorem double_shear_swap (hAlphaNeGamma : α ≠ γ) (s t : ZMod p) : doubleShear E α γ t s ∘ Equiv.swap α γ = doubleShear E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [doubleShear, singleShear, update_of_ne hAlphaNeGamma]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [doubleShear, singleShear, update_of_ne hAlphaNeGamma]
  · simp [doubleShear, singleShear, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : Uniform2 fun ω δ => E δ ω) (hAlphaNeGamma : α ≠ γ)
include hE hAlphaNeGamma

omit [Fact p.Prime] in
theorem uniform_singleShear (s : ZMod p) : Uniform2 fun ω δ => singleShear E α γ s δ ω :=
  shear_eq_update_one_mul (E := E) s ▸ uniform_update_unit hE hAlphaNeGamma isUnit_one _

theorem uniform_double_shear {s t : ZMod p} (h : s ≠ t) : Uniform2 fun ω δ => doubleShear E α γ s t δ ω :=
  double_shear_eq_update (E := E) hAlphaNeGamma s t ▸ uniform_update_unit (uniform_singleShear hE
      hAlphaNeGamma s) hAlphaNeGamma.symm (is_unit_val_sub_of_ne h) _

variable {W : PrimeCoordinates.ResidueClosureModel p} {η : ℝ} {Λ : Finset ℝ} (𝒥 :
    PrimeCoordinates.CombinationSystem W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem comb_update_of_tail_le {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, tailWeight (fun j => w (α, l, j)) m ≤ tailWeight (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.shear_invariance E w α γ β χ 0 hAlphaNeGamma hE h

theorem comb_update_eq_shear_of_shifted_tail_le {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, tailWeight (fun j => w (α, l, j)) (m + 1) ≤ tailWeight (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (singleShear E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.shear_invariance (singleShear E α γ s) w α γ β χ' 1 hAlphaNeGamma (uniform_singleShear hE hAlphaNeGamma s) h, singleShear, update_idem]
  congr 2
  funext ω
  simp only [hs, shearValue, update_self, update_of_ne hAlphaNeGamma.symm, Fin.val_one, pow_one]
  ring

theorem comb_shear_of_tail_le (s : ZMod p) (h : ∀ l m, tailWeight (fun j => w (α, l, j)) m ≤ tailWeight (fun j => w (γ, l, j)) m) :
    𝒥.comb (singleShear E α γ s) w = 𝒥.comb E w := by
  rw [shear_eq_update_one_mul, comb_update_of_tail_le hE hAlphaNeGamma 𝒥 isUnit_one _ h]

theorem comb_shear_eq_double_of_tail_ge {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, tailWeight (fun j => w (γ, l, j)) m ≤ tailWeight (fun j => w (α, l, j)) m) :
    𝒥.comb (singleShear E α γ s) w = 𝒥.comb (doubleShear E α γ s t) w := by
  rw [double_shear_eq_update hAlphaNeGamma, comb_update_of_tail_le (uniform_singleShear hE hAlphaNeGamma s) hAlphaNeGamma.symm 𝒥
      (is_unit_val_sub_of_ne hst) _ h]

theorem comb_shear_eq_double_swap {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, tailWeight (fun j => w (γ, l, j)) m ≤ tailWeight (fun j => w (α, l, j)) m) :
    𝒥.comb (singleShear E α γ t) w = 𝒥.comb (doubleShear E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [comb_shear_eq_double_of_tail_ge hE hAlphaNeGamma 𝒥 hst.symm h, ← double_shear_swap hAlphaNeGamma s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (uniform_double_shear hE hAlphaNeGamma hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end AuxiliaryTheory.GrowthScaleModels.ElementaryShear
