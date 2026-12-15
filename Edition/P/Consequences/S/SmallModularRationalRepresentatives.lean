/- Reading edition
Shows that every residue k modulo a prime p admits integers u and v with v positive, vk ≡
u modulo p, and both squares at most p.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem exists_small_modular_fraction {p : ℕ} [Fact p.Prime] (k : ZMod p) :
    ∃ u v : ℤ, 0 < v ∧ u ^ 2 ≤ p ∧ v ^ 2 ≤ p ∧ (v : ZMod p) * k = u := by
  set r := Nat.sqrt p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hrp : r < p := Nat.sqrt_lt_self hp1
  have hR5 : (r : ℤ) ^ 2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have key : ∃ u v : ℤ, v ≠ 0 ∧ |u| ≤ r ∧ |v| ≤ r ∧ (v : ZMod p) * k = u := by
    have hcard : (Finset.univ : Finset (ZMod p)).card <
        (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).card := by
      rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range, ← pow_two]
      exact Nat.lt_succ_sqrt' p
    obtain ⟨a, ha, b, hb, hab, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun q : ℕ × ℕ => ((q.1 : ZMod p) - k * q.2)) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.mem_product, Finset.mem_range] at ha hb
    have hcong : (((a.2 : ℤ) - b.2 : ℤ) : ZMod p) * k = (((a.1 : ℤ) - b.1 : ℤ) : ZMod p) := by
      push_cast
      linear_combination (-1 : ZMod p) * hf
    refine ⟨(a.1 : ℤ) - b.1, (a.2 : ℤ) - b.2, ?_, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩, hcong⟩
    intro hWitness
    rw [hWitness, Int.cast_zero, zero_mul, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at hcong
    have hu : (a.1 : ℤ) - b.1 = 0 :=
      Int.eq_zero_of_abs_lt_dvd hcong (abs_lt.mpr ⟨by omega, by omega⟩)
    exact hab (Prod.ext (by omega) (by omega))
  obtain ⟨u, v, hWitness, hu, hv', h⟩ := key
  have hu2 : u ^ 2 ≤ p := by
    have := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at this
    exact this.trans hR5
  have hVSpec3 : v ^ 2 ≤ p := by
    have := pow_le_pow_left₀ (abs_nonneg v) hv' 2
    rw [sq_abs] at this
    exact this.trans hR5
  rcases hWitness.lt_or_gt with hneg | hpos
  · refine ⟨-u, -v, neg_pos.mpr hneg, by rwa [neg_sq], by rwa [neg_sq], ?_⟩
    push_cast
    rw [neg_mul, h]
  · exact ⟨u, v, hpos, hu2, hVSpec3, h⟩

end ArithmeticResults.DegreeTheory
