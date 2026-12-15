/- Reading edition
Shows single and double shear updates of coordinate families over ℤ/pⁿ stay nondegenerate
using unit coefficients, and compares weighted combinations before and after shears under
ordered level hypotheses.
-/

module

public import P.AuxiliaryBounds.H.HeightStatementInterpolationDefinitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.SignedDigits
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone PrimeCoordinates Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section Uniform2
variable {R : Type} [CommRing R] [Fintype R] {E : σ → SampleDomain → R}

theorem nondegenerate_update_unimodular (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    Uniform2 fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  rcases hβ with ⟨u, rfl⟩
  have hGammaNeAlpha : γ ≠ α := hNonzero.symm
  let sh : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (↑u * x α + χ * x γ)
      invFun := fun y => update y α (↑u⁻¹ * (y α - χ * y γ))
      left_inv := fun x => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, hGammaNeAlpha]
      right_inv := fun y => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, hGammaNeAlpha] }
  convert hE.comp (uniform_fibers_equiv sh) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [sh, hδ]

theorem nondegenerate_fin_two_iff_pair (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ) : Uniform2 fun ω => (E α ω, E γ ω) := by
  exact hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨fun δ => if δ = α then x.1 else x.2, Prod.ext (by simp) (by simp [hNonzero.symm])⟩)
end Uniform2

section PrimePowers2
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem nonempty_lift_int {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduceModPrime β = reduceModPrime χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  unfold reduceModPrime at h
  have hMulModEq : ((β.val * s.val : ℕ) : ZMod p) = ((χ.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val s, mul_comm]; exact h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 hMulModEq)
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  have hk' := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at hk'
  linear_combination hk'

theorem exists_eq_reduce_mod_prime_add_mul (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduceModPrime χ).val + p * χ' := by
  refine ⟨((χ.val / p : ℕ) : ZMod (p ^ n)), ?_⟩
  rw [reduceModPrime, ZMod.val_natCast, one_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val χ, ← Nat.mod_add_div χ.val p]
  push_cast; ring

theorem isUnit_sub_val {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  have hNotDvdSub : ¬ (p : ℤ) ∣ (t.val : ℤ) - s.val := fun d => h <| Eq.symm <| sub_eq_zero.1 <| by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d
  have hcop : IsCoprime ((p : ℤ) ^ n) ((t.val : ℤ) - s.val) := ((Irreducible.coprime_iff_not_dvd hirr).2 hNotDvdSub).pow_left
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by rwa [Nat.cast_pow])
end PrimePowers2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)}

def shearCoord (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : SampleDomain) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def joinedRays (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → SampleDomain → ZMod (p ^ n) :=
  update E α (shearCoord E α γ s)
def doubleShear2 (E : σ → SampleDomain → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → SampleDomain → ZMod (p ^ n) :=
  update (joinedRays E α γ s) γ (shearCoord E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem shear_eq_update (s : ZMod p) : joinedRays E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  unfold joinedRays shearCoord
  simp only [one_mul]

theorem shear_eq_update_of_ne (hNonzero : α ≠ γ) (s t : ZMod p) : doubleShear2 E α γ s t = update (joinedRays E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * joinedRays E α γ s γ ω + 1 * joinedRays E α γ s α ω := by
  unfold doubleShear2; congr 1; ext ω
  simp only [joinedRays, shearCoord, update_self, update_of_ne hNonzero.symm]
  ring

theorem doubleShear_comp_swap (hNonzero : α ≠ γ) (s t : ZMod p) : doubleShear2 E α γ t s ∘ Equiv.swap α γ = doubleShear2 E α γ s t := by
  funext δ
  by_cases hα : δ = α
  · subst hα; simp [doubleShear2, joinedRays, update_of_ne hNonzero]
  by_cases hγ : δ = γ
  · subst hγ; simp [doubleShear2, joinedRays, update_of_ne hNonzero]
  simp [doubleShear2, joinedRays, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ)
include hE hNonzero

omit [Fact p.Prime] in
theorem nondegenerate_shear (s : ZMod p) : Uniform2 fun ω δ => joinedRays E α γ s δ ω := by
  rw [shear_eq_update (E := E) s]; exact nondegenerate_update_unimodular hE hNonzero isUnit_one _

theorem nondegenerate_doubleShear {s t : ZMod p} (h : s ≠ t) : Uniform2 fun ω δ => doubleShear2 E α γ s t δ ω := by
  rw [shear_eq_update_of_ne (E := E) hNonzero s t]; exact nondegenerate_update_unimodular (nondegenerate_shear hE hNonzero s) hNonzero.symm (isUnit_sub_val h) _

variable {W : PrimeCoordinates.ResidueClosureModel p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeCoordinates.WeightedLevelCombination W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem comb_update_unit {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, level2 (fun j => w (α, l, j)) m ≤ level2 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  rcases hβ with ⟨u, rfl⟩
  simpa using 𝒥.shearMatrix E w α γ u χ 0 hNonzero hE h

theorem comb_update_eq_shear {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, level2 (fun j => w (α, l, j)) (m + 1) ≤ level2 (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (joinedRays E α γ s) w := by
  rcases hβ with ⟨u, rfl⟩
  have key := 𝒥.shearMatrix (joinedRays E α γ s) w α γ u χ' 1 hNonzero (nondegenerate_shear hE hNonzero s) h
  rw [← key, joinedRays, update_idem]
  congr 2; ext ω
  rw [hs]; simp only [shearCoord, update_self, update_of_ne hNonzero.symm, Fin.val_one, pow_one]; ring

theorem comb_shear_eq (s : ZMod p) (h : ∀ l m, level2 (fun j => w (α, l, j)) m ≤ level2 (fun j => w (γ, l, j)) m) :
    𝒥.comb (joinedRays E α γ s) w = 𝒥.comb E w := by
  have := comb_update_unit hE hNonzero 𝒥 isUnit_one (s.val : ZMod (p ^ n)) h
  rwa [← shear_eq_update] at this

theorem comb_shear_eq_doubleShear {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, level2 (fun j => w (γ, l, j)) m ≤ level2 (fun j => w (α, l, j)) m) :
    𝒥.comb (joinedRays E α γ s) w = 𝒥.comb (doubleShear2 E α γ s t) w := by
  rw [shear_eq_update_of_ne hNonzero]; exact (comb_update_unit (nondegenerate_shear hE hNonzero s) hNonzero.symm 𝒥 (isUnit_sub_val hst) 1 h).symm

theorem comb_shear_swap {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, level2 (fun j => w (γ, l, j)) m ≤ level2 (fun j => w (α, l, j)) m) :
    𝒥.comb (joinedRays E α γ t) w = 𝒥.comb (doubleShear2 E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  have hsub := 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (nondegenerate_doubleShear hE hNonzero hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq
  rw [comb_shear_eq_doubleShear hE hNonzero 𝒥 hst.symm h, hsub]; simp only [Equiv.coe_toEmbedding]; rw [doubleShear_comp_swap hNonzero s t]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.SignedDigits
