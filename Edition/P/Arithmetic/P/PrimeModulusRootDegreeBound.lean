/- Reading edition
Bounds the number of polynomial roots modulo a prime by the polynomial degree when the
prime does not divide the leading coefficient.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace PrimeRootCountDegreeBound

theorem map_zmod_ne_zero_of_leadingCoeff {f : ℤ[X]} {p : ℕ} (hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hlc
  have := congrArg (fun g : (ZMod p)[X] => g.coeff f.natDegree) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact this

theorem isRoot_zmod_of_dvd_eval {f : ℤ[X]} {p : ℕ} {x : ℤ} (hx : (p : ℤ) ∣ f.eval x) :
    (f.map (Int.castRingHom (ZMod p))).IsRoot (x : ZMod p) := by
  rw [IsRoot, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hx

theorem natCast_zmod_injOn_range (p : ℕ) : Set.InjOn (fun x : ℕ => (x : ZMod p)) (Finset.range p : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

end PrimeRootCountDegreeBound

open PrimeRootCountDegreeBound in
theorem prime_root_count_degree_bound : PrimeRootCountDegreeBound := by
  intro f p hp hlead
  have := Fact.mk hp
  classical
  have hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set g := f.map (Int.castRingHom (ZMod p))
  have hg0 : g ≠ 0 := map_zmod_ne_zero_of_leadingCoeff hlc
  have hDegEq : g.natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hlc
  unfold rootCountMod2
  calc _ ≤ g.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0]
          have := isRoot_zmod_of_dvd_eval (f := f) (p := p) hx.2
          simpa only [Int.cast_natCast] using this
        · exact (natCast_zmod_injOn_range p).mono (by intro x hx; simp only [Finset.coe_filter] at hx; simpa using hx.1)
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' _
    _ = f.natDegree := hDegEq

end ArithmeticCore.PolynomialValues2
