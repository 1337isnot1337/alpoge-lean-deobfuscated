/- Reading edition
Combines CM field properties with a uniform counting hypothesis to select a finite list
using the dimension and the ceiling of an exponential height bound.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.G.GroupIsomorphismsAndPrimeIdealBounds
import P.AdditionalResults.A.AbelianVarietyArithmeticAndEnumeration
set_option autoImplicit false

open CategoryTheory NumberField Module Additive in
theorem CanonicalHeights2.P.selectByRank (wd : NumberFieldHeights4.CMFieldProperties2) (height_bound_of_offdiag : ∃ B, NumberFieldHeights4.Count2 B) : CanonicalHeights2.CompanionStatement := by
  intro K _ g H
  obtain ⟨B, c⟩ := height_bound_of_offdiag
  obtain ⟨l, -, hl⟩ := c (g + _) (_ + _ + ⌈Real.exp H⌉₊) K (le_min (Nat.le_add_left _ g) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨l.map fun A : NumberFieldHeights4.AbelianVariety2 K => ArithmeticCore.AbelianHeights2.AbelianVariety2.mk A.toGrp.X A.toGrp.grp A.proper A.integral, fun A d ⟨_, ⟨S, s1, s2⟩, _⟩ => ?_⟩
  obtain ⟨A', m, ⟨e⟩⟩ := hl ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨d.le.trans (Nat.le_add_right _ _), fun w u => (((wd.1 K).2 _).2.1 w).2 (by
    intro p _ e s n P h1 h2 h3 h4
    exact congrArg (fun Q : A.geometricPoints2 => (toMul Q).left) (s1 w (fun a => u (GroupIsoAndPrimeIdeals.factorial_mem_prime_of_log_norm_bound s2 (Nat.le_add_left _ _) a))
      (AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun q => by rw [eq_ratCast (algebraMap ℚ _) q, map_ratCast]) (fun x => s.commutes x)
      ⟨p, inferInstance, e, h1, h2⟩ n (ofMul P) h3 h4))⟩
  exact ⟨_, List.mem_map_of_mem m, GroupIsoAndPrimeIdeals.exists_underlying_iso_isMonHom e⟩
