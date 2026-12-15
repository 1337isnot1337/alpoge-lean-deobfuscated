/- Reading edition
Proves bijective transport of nondegeneracy together with elementary natural-number
division, remainder, and ZMod identities decomposing integers and residues into three
mixed-radix digit parts.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

namespace MixedRadixSplit

theorem nondegenerate_comp_bijective2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ}
    (hf : Function.Bijective f) : Uniform2 (f ∘ E) := by
  refine ⟨h.1.comp f, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := hf.2 c
  have hEventEq : (fun ω => (f ∘ E) ω = f a) = (fun ω => E ω = a) :=
    funext fun ω => propext hf.1.eq_iff
  rw [hEventEq, h.2 a, Fintype.card_of_bijective hf]

theorem eq_of_mod_eq_and_div_eq {a b k : ℕ} (h1 : a % k = b % k) (h2 : a / k = b / k) : a = b := by
  rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]

theorem mod_eq_of_zmod_natCast_eq {a b n : ℕ} (h : (a : ZMod n) = (b : ZMod n)) : a % n = b % n := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast] using this

theorem nat_div_lt_of_lt_mul {a k n : ℕ} (hk : 0 < k) (h : a < k * n) : a / k < n :=
  (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact h)

theorem nat_eq_mixed_radix_split (m0 M a : ℕ) :
    a = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) * (m0 * M) + a % m0) := by
  have h1 := Nat.div_add_mod a (m0 * M)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) = q at h1 ⊢
  generalize a % (m0 * M) = r at h1 h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h1
  subst h2
  ring

theorem mod_mul_eq_mixed_radix_split (m0 M v₁ a : ℕ) :
    a % (m0 * M * v₁) = m0 * (a % (m0 * M) / m0) + (a / (m0 * M) % v₁ * (m0 * M) + a % m0) := by
  have h0 := Nat.mod_mul (x := a) (a := m0 * M) (b := v₁)
  have h2 := Nat.div_add_mod (a % (m0 * M)) m0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] at h2
  rw [h0]
  generalize a % m0 = t at h2 ⊢
  generalize a / (m0 * M) % v₁ = q
  generalize a % (m0 * M) = r at h2 ⊢
  generalize r / m0 = s at h2 ⊢
  subst h2
  ring

end MixedRadixSplit

end ZeroEstimates.Field
