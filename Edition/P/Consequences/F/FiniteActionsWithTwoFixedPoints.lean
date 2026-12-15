/- Reading edition
Classifies finite actions where each nonidentity element fixes exactly two points into
trivial groups, actions preserving a distinguished pair, or exceptional groups of orders
12, 24 or 60.
-/

module

public import P.Consequences.O.OrbitDefectCounting
public import P.Consequences.B.BranchDivisorClassification

@[expose] public section

namespace ArithmeticResults

private theorem card_orbit_mul_card_stabilizer {H X : Type*} [Group H] [MulAction H X] (x : X) :
    Nat.card (MulAction.orbit H x) * Nat.card (MulAction.stabilizer H x) = Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H x)

private theorem card_quotient_orbit_dvd_card_group {H X : Type*} [Group H] [MulAction H X]
    (ω : MulAction.orbitRel.Quotient H X) : Nat.card ω.orbit ∣ Nat.card H := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [MulAction.orbitRel.Quotient.orbit_mk]
  exact Dvd.intro _ (card_orbit_mul_card_stabilizer x)

private theorem smul_eq_of_card_orbit_one {H X : Type*} [Group H] [MulAction H X] {x : X}
    (hx : Nat.card (MulAction.orbit H x) = 1) (h : H) : h • x = x := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one] at hx
  obtain ⟨z, hz⟩ := hx
  have h1 : h • x ∈ MulAction.orbit H x := MulAction.mem_orbit x h
  have h2 : x ∈ MulAction.orbit H x := MulAction.mem_orbit_self x
  rw [hz, Set.mem_singleton_iff] at h1 h2
  exact h1.trans h2.symm

private theorem fix_or_swap_of_orbit_pair {H X : Type*} [Group H] [MulAction H X] {a b : X} (hab : a ≠ b)
    (hO : MulAction.orbit H a = {a, b}) (h : H) :
    h • a = a ∧ h • b = b ∨ h • a = b ∧ h • b = a := by
  have ha : h • a ∈ MulAction.orbit H a := MulAction.mem_orbit a h
  have hb : h • b ∈ MulAction.orbit H a :=
    MulAction.mem_orbit_of_mem_orbit h (by rw [hO]; exact Or.inr rfl)
  have hSmulNe : h • a ≠ h • b := fun e => hab (smul_left_cancel h e)
  rw [hO] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hSmulNe
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) hSmulNe

private theorem exists_ne_one_of_one_lt_card {H : Type*} [Group H] [Finite H] {K : Subgroup H}
    (hK : 1 < Nat.card K) : ∃ h ∈ K, h ≠ 1 := by
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hK
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  exact ⟨k, k.2, fun e => hk (Subtype.ext e)⟩

theorem trichotomy_of_two_fixed_points {H X : Type*} [Group H] [Finite H] [MulAction H X]
    [Finite X] (h2 : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2) :
    Nat.card H = 1 ∨
    (∃ x y : X, x ≠ y ∧ (∀ h : H, h • x = x ∧ h • y = y ∨ h • x = y ∧ h • y = x) ∧
      ∃ h : H, h ≠ 1 ∧ h • x = x ∧ h • y = y) ∨
    (Nat.card H ∈ ({12, 24, 60} : Finset ℕ) ∧ ∀ h : H, ∃ e ∈ Finset.Icc 1 5, h ^ e = 1) := by
  classical
  have hn : 0 < Nat.card H := Nat.card_pos
  have : Finite (MulAction.orbitRel.Quotient H X) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  let f : MulAction.orbitRel.Quotient H X → ℕ := fun ω => Nat.card ω.orbit
  have hf : ∀ x : X, f (Quotient.mk'' x) = Nat.card (MulAction.orbit H x) := fun x => by
    simp only [f, MulAction.orbitRel.Quotient.orbit_mk]
  let T := Finset.univ.filter (fun ω => f ω < Nat.card H)
  have hs : ∀ d ∈ T.val.map f, d ∣ Nat.card H ∧ d < Nat.card H := by
    intro d hd
    obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hd
    exact ⟨card_quotient_orbit_dvd_card_group ω, (Finset.mem_filter.mp hω).2⟩
  have hsum : ((T.val.map f).map (Nat.card H - ·)).sum = 2 * (Nat.card H - 1) := by
    rw [← orbit_defect_sum_of_two_fixed_points h2, finsum_eq_sum_of_fintype, Multiset.map_map]
    change ∑ ω ∈ T, (Nat.card H - f ω) = _
    exact Finset.sum_filter_of_ne (fun ω _ h => by omega)
  rcases branch_divisor_classification hn hs hsum with h1 | hEntry17 | h2s | ⟨hmem, h5⟩
  · exact Or.inl h1
  · by_cases hn1 : Nat.card H = 1
    · exact Or.inl hn1
    have hT : T.card = 2 := by simpa using congrArg Multiset.card hEntry17
    obtain ⟨a, b, hab, hTEq⟩ := Finset.card_eq_two.mp hT
    have hAllOne : ∀ ω ∈ T, f ω = 1 := fun ω hω => by
      have hm : f ω ∈ T.val.map f := Multiset.mem_map_of_mem f hω
      rw [hEntry17] at hm
      simpa using hm
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk''_surjective b
    have fx := smul_eq_of_card_orbit_one (H := H)
      ((hf x).symm.trans (hAllOne _ (by rw [hTEq]; simp)))
    have hFixedEq := smul_eq_of_card_orbit_one (H := H)
      ((hf y).symm.trans (hAllOne _ (by rw [hTEq]; simp)))
    have hxy : x ≠ y := fun e => hab (e ▸ rfl)
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    exact Or.inr (Or.inl ⟨x, y, hxy, fun g => Or.inl ⟨fx g, hFixedEq g⟩, h, hh, fx h, hFixedEq h⟩)
  · obtain ⟨ω, hω, hfEqTwo⟩ := Multiset.mem_map.mp h2s
    have hlt := (Finset.mem_filter.mp hω).2
    obtain ⟨x0, rfl⟩ := Quotient.mk''_surjective ω
    rw [hf] at hfEqTwo hlt
    obtain ⟨a, b, hab, hO⟩ := Set.ncard_eq_two.mp ((Nat.card_coe_set_eq _).symm.trans hfEqTwo)
    have ha : a ∈ MulAction.orbit H x0 := by rw [hO]; exact Or.inl rfl
    have hOrbitA : MulAction.orbit H a = {a, b} := (MulAction.orbit_eq_iff.mpr ha).trans hO
    have hcard := card_orbit_mul_card_stabilizer (H := H) a
    rw [MulAction.orbit_eq_iff.mpr ha, hfEqTwo] at hcard
    obtain ⟨h, hst, hh⟩ := exists_ne_one_of_one_lt_card (K := MulAction.stabilizer H a)
      (by omega)
    have hFixA : h • a = a := hst
    have hfb : h • b = b := by
      rcases fix_or_swap_of_orbit_pair hab hOrbitA h with hCase | hCase
      · exact hCase.2
      · exact absurd (hFixA.symm.trans hCase.1) hab
    exact Or.inr (Or.inl ⟨a, b, hab, fix_or_swap_of_orbit_pair hab hOrbitA, h, hh, hFixA, hfb⟩)
  · refine Or.inr (Or.inr ⟨hmem, fun h => ?_⟩)
    by_cases hh : h = 1
    · exact ⟨1, by simp, by simp [hh]⟩
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := {x : X | h • x = x})
      (by rw [h2 h hh]; norm_num)
    have hst : h ∈ MulAction.stabilizer H x := hx
    have hcard := card_orbit_mul_card_stabilizer (H := H) x
    have hStabNontriv : 1 < Nat.card (MulAction.stabilizer H x) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨h, hst⟩, 1, fun e => hh (congrArg Subtype.val e)⟩⟩
    have hOrbitPos : 0 < Nat.card (MulAction.orbit H x) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, inferInstance⟩
    have hlt : Nat.card (MulAction.orbit H x) < Nat.card H := by nlinarith
    have hOrbitMem : Nat.card (MulAction.orbit H x) ∈ T.val.map f := by
      rw [← hf]
      exact Multiset.mem_map_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf]⟩)
    have hle := h5 _ hOrbitMem
    have hStabCardLeFive : Nat.card (MulAction.stabilizer H x) ≤ 5 := by nlinarith
    refine ⟨Nat.card (MulAction.stabilizer H x), Finset.mem_Icc.mpr ⟨by omega, hStabCardLeFive⟩, ?_⟩
    have hPowCard := pow_card_eq_one' (G := MulAction.stabilizer H x) (x := ⟨h, hst⟩)
    exact congrArg Subtype.val hPowCard

end ArithmeticResults
