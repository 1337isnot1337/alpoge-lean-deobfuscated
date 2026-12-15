/- Reading edition
Shows that splicing residues mod s of one ZMod-valued family with a quotient family is a
bijection, coordinatewise and over index families, and therefore preserves nondegeneracy
of paired random variables, including an auxiliary variable.
-/

module
public import P.AuxiliaryBounds.M.ModulusSwitchingAndTransvection
public import P.ZeroEstimates.R.RandomizedBaseSplitCoupling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.Restrict2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem pos_of_dvd_neZero {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne M (Nat.eq_zero_of_zero_dvd (h ▸ hs))

private theorem splice_val_eq {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : ResidueVector D N)
    (r : ResidueVector D (N₁ / s)) (j : D) : (splitLowDigits s x r j).val = (x j).val % s + s * (r j).val := by
  have hs0 : 0 < s := pos_of_dvd_neZero hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by omega)

private theorem splice_pair_bijective {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : ResidueVector D N × ResidueVector D (N₁ / s) => (splitLowDigits s p.1 p.2, splitHighDigits s p.1 p.2) := by
  have hs0 : 0 < s := pos_of_dvd_neZero hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := by
      intro j
      have e1 := congrArg (fun y => (y j).val % s) h1
      simpa only [splice_val_eq hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using e1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      simp only [splice_val_eq hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have hREq : r = r' := funext hr
    subst hREq
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [splitHighDigits, sub_left_inj] at e2
      have hb : ∀ y : ResidueVector D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have hValEq := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at hValEq
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, hValEq]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [ResidueVector, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem splice_family_bijective {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :
    Function.Bijective fun p : (∀ i, ResidueVector D (N i)) × (∀ i, ResidueVector D (N₁ i / s)) =>
      ((fun i => (splitLowDigits s (p.1 i) (p.2 i) : ResidueVector D (N₁ i))),
        (fun i => (splitHighDigits s (p.1 i) (p.2 i) : ResidueVector D (N i / s)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨t', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : ∀ i, (t i, r i) = (t' i, r' i) := fun i =>
      (splice_pair_bijective (D := D) (hs i).1 (hs i).2).1
        (Prod.ext (congrFun h1 i) (congrFun h2 i))
    exact Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1) (funext fun i => (Prod.mk.inj (hi i)).2)
  · have hc : ∀ i, Fintype.card (ResidueVector D (N i)) * Fintype.card (ResidueVector D (N₁ i / s)) =
        Fintype.card (ResidueVector D (N₁ i)) * Fintype.card (ResidueVector D (N i / s)) := fun i => by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_of_bijective (splice_pair_bijective (D := D) (hs i).1 (hs i).2)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
      Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hc i

theorem nondegenerate_splice_pair {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, SampleDomain → ResidueVector D (N i)} {R : ∀ i, SampleDomain → ResidueVector D (N₁ i / s)}
    (h : Uniform2 (pair2 (fun o i => T i o) (fun o i => R i o))) :
    Uniform2 (pair2 (fun o i => (splitLowDigits s (T i o) (R i o) : ResidueVector D (N₁ i)))
      (fun o i => (splitHighDigits s (T i o) (R i o) : ResidueVector D (N i / s)))) := by
  exact Locality.nondegenerate_comp_equiv h (Equiv.ofBijective _ (splice_family_bijective (D := D) s N N₁ hs))

theorem nondegenerate_splice_pair_with_aux {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, SampleDomain → ResidueVector D (N i)} {R : ∀ i, SampleDomain → ResidueVector D (N₁ i / s)} {Θ : Type} [Fintype Θ] (V : SampleDomain → Θ)
    (h : Uniform2 (pair2 V (pair2 (fun o i => T i o) (fun o i => R i o)))) :
    Uniform2 (pair2 V (pair2 (fun o i => (splitLowDigits s (T i o) (R i o) : ResidueVector D (N₁ i)))
      (fun o i => (splitHighDigits s (T i o) (R i o) : ResidueVector D (N i / s))))) := by
  exact Locality.nondegenerate_comp_equiv h
    (Equiv.prodCongr (Equiv.refl Θ) (Equiv.ofBijective _ (splice_family_bijective (D := D) s N N₁ hs)))

end ZeroEstimates.Field.Quantitative2.LowerBound.Restrict2
