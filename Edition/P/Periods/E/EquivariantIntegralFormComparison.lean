/- Reading edition
Constructs trace duals on fixed endomorphism subrings and derives a computable comparison
bound for two compatible forms under an equivariant integral unit.
-/

import P.Periods.T.TwistedFormActionsAndTraceRigidity
import P.Periods.I.IntegralFormComparisonByLatticeEmbedding

namespace PeriodLatticeRealization

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def fixedEndomorphismSubring (α : G →* RingAut (endomorphismRing j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (endomorphismRing j).subtype

private theorem mem_fixedEndomorphismSubring_iff {α : G →* RingAut (endomorphismRing j)} {a : Matrix κ κ ℤ} :
    a ∈ fixedEndomorphismSubring α ↔ ∃ h : a ∈ endomorphismRing j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [fixedEndomorphismSubring, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem exists_trace_dual_element [Fintype G] (α : G →* RingAut (endomorphismRing j)) {d : ℕ} (dual : HasTraceDuality j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) (φ : fixedEndomorphismSubring α →+ ℤ) :
    ∃ b : fixedEndomorphismSubring α, ∀ a : fixedEndomorphismSubring α, (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : endomorphismRing j) : ((∑ s, α s a : endomorphismRing j) : Matrix κ κ ℤ) ∈ fixedEndomorphismSubring α :=
    mem_fixedEndomorphismSubring_iff.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : endomorphismRing j →+ fixedEndomorphismSubring α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := mem_fixedEndomorphismSubring_iff.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) : ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one, map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : endomorphismRing j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

def equivariantFormComparisonBound (t : ℕ) : ℕ := formComparisonBound2 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

theorem computable_equivariant_form_bound : Computable equivariantFormComparisonBound :=
  computable_form_comparison_bound.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem exists_equivariant_unit_bounded_form : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2) (E E' : Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t → HasTraceDuality j t.factorial → IsPolarizationForm j E t.factorial → IsPolarizationForm j E' t.factorial →
    (∀ s, ScalesPolarization (ρ s) (χ s) E E) → (∀ s, ScalesPolarization (ρ s) (χ s) E' E') →
    (∀ s a, IntertwinesComplex j j a → ∃ a', IntertwinesComplex j j a' ∧ IntertwinesGalois (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ IntertwinesComplex j j u ∧ (∀ s, IntertwinesGalois (ρ s) (ρ s) u u) ∧
      (jᵀ * (equivariantFormComparisonBound t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual hDualFst hDualSnd conj conj' lin
  obtain ⟨α, hα⟩ := exists_centralizer_conjugation_action lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (ProfiniteIntegers2.int_dvd_of_coe_dvd (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ProfiniteIntegers2) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, ScalesPolarization (ρ s) (χ s) F F) (s) (a b : endomorphismRing j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E := ProfiniteIntegers2.map_injective12 (by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hα, similitude_iff_twisted_form_action.1 (hF s),
      similitude_iff_twisted_form_action.1 (conj s), ← twisted_form_action_mul_right, ← twisted_form_action_transpose_mul, ← transpose_map,
      ← map_int_matrix_mul, ← map_int_matrix_mul, e])
  let π : ProfiniteIntegers2 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    hDualFst.aut_eq_one_of_congruent_mod_sixteen t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t := (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (hPolarization2 : IsPolarizationForm j F t.factorial) (hF : ∀ s, ScalesPolarization (ρ s) (χ s) F F) :
      ∀ a ∈ fixedEndomorphismSubring β, ∀ b, F * b = aᵀ * E → b ∈ fixedEndomorphismSubring β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := mem_fixedEndomorphismSubring_iff.1 ha
    refine mem_fixedEndomorphismSubring_iff.2 ⟨hPolarization2.mem_of_adjoint_relation hDualFst ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, hPolarization2.mem_of_adjoint_relation hDualFst ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := hPolarization2.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y => nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := exists_unit_with_bounded_pullback κ j (fixedEndomorphismSubring β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (mem_fixedEndomorphismSubring_iff.1 ha).1)
    (hDualFst.of_dvd3 d) (hDualSnd.of_dvd3 d) (closed hDualFst conj) (closed hDualSnd conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (exists_trace_dual_element β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a => (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := mem_fixedEndomorphismSubring_iff.1 hu
  refine ⟨u, unit, intertwines_self_iff_mem.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [IntertwinesGalois]
  conv_rhs => rw [show u.map ((↑) : ℤ → ProfiniteIntegers2) = _ from this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end PeriodLatticeRealization
