/- Reading edition
Constructs representatives for all nonzero cosets of one period lattice in another using a
finite grid of fractional periods.
-/

module
public import P.Consequences.C.CommonMultiplierForNestedPeriodLatticesPart2

@[expose] public section

namespace ArithmeticResults

private noncomputable def fractionalPeriodGrid (L : PeriodPair) (n : ℕ) : Finset ℂ :=
  (Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n).image
    fun p => ((p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) / n

private theorem exists_grid_rep_of_multiple_mem {L : PeriodPair} {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : (n : ℂ) * z ∈ L.lattice) : ∃ f ∈ fractionalPeriodGrid L n, z - f ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨((a % n : ℤ) * L.ω₁ + (b % n : ℤ) * L.ω₂) / n, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(a % n, b % n), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hnz.ne', Int.emod_lt_of_pos _ hnz⟩,
      ⟨Int.emod_nonneg _ hnz.ne', Int.emod_lt_of_pos _ hnz⟩⟩
  · refine PeriodPair.mem_lattice.mpr ⟨a / n, b / n, ?_⟩
    have ha : ((a % n : ℤ) : ℂ) = a - n * ((a / n : ℤ) : ℂ) := by
      rw [Int.emod_def]; push_cast; ring
    have hb : ((b % n : ℤ) : ℂ) = b - n * ((b / n : ℤ) : ℂ) := by
      rw [Int.emod_def]; push_cast; ring
    rw [ha, hb]
    field_simp
    linear_combination hab

theorem exists_nonzero_lattice_coset_reps {L L' : PeriodPair} (h : L.lattice ≤ L'.lattice) :
    ∃ s : Finset ℂ, NonzeroLatticeCosetRepresentatives L L' s := by
  classical
  obtain ⟨n, hn, hmul⟩ := exists_pos_mul_mem_of_lattice_le h
  let q : ℂ → ℂ ⧸ L.lattice.toAddSubgroup := QuotientAddGroup.mk
  have hout : ∀ t : ℂ, (q t).out - t ∈ L.lattice := fun t => by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_out_eq_add (s := L.lattice.toAddSubgroup) t
    have hc' : (q t).out = t + c := hc
    rw [hc', add_sub_cancel_left]
    exact c.2
  have hq : ∀ t t' : ℂ, t - t' ∈ L.lattice → q t = q t' := fun t t' htt' => by
    refine QuotientAddGroup.eq.mpr ?_
    have : -t + t' = -(t - t') := by ring
    rw [this]
    exact neg_mem htt'
  let F := (fractionalPeriodGrid L n).filter fun t => t ∈ L'.lattice ∧ t ∉ L.lattice
  refine ⟨(F.image q).image Quotient.out, h, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hfMem24, hfNotMem4⟩ := Finset.mem_filter.mp hf
    have hd := hout f
    refine ⟨?_, fun hL => hfNotMem4 ?_⟩
    · have := add_mem hfMem24 (h hd)
      rwa [add_sub_cancel] at this
    · have := sub_mem hL hd
      rwa [sub_sub_cancel] at this
  · intro t ht t' ht' htt'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨f', -, rfl⟩ := Finset.mem_image.mp hc'
    have e := hq _ _ htt'
    have e1 : q (q f).out = q f := QuotientAddGroup.out_eq' (q f)
    have e2 : q (q f').out = q f' := QuotientAddGroup.out_eq' (q f')
    rw [e1, e2] at e
    rw [e]
  · intro z hz
    by_cases hzMem44 : z ∈ L.lattice
    · exact Or.inl hzMem44
    right
    obtain ⟨f, hf, hzf⟩ := exists_grid_rep_of_multiple_mem hn (hmul z hz)
    have hfMem24 : f ∈ L'.lattice := by
      have := sub_mem hz (h hzf)
      rwa [sub_sub_cancel] at this
    have hfNotMem4 : f ∉ L.lattice := fun hL => hzMem44 (by
      have := add_mem hzf hL
      rwa [sub_add_cancel] at this)
    refine ⟨(q f).out, Finset.mem_image.mpr ⟨q f, Finset.mem_image.mpr ⟨f, ?_, rfl⟩, rfl⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hf, hfMem24, hfNotMem4⟩
    · have := sub_mem hzf (hout f)
      have e : z - f - ((q f).out - f) = z - (q f).out := by ring
      rwa [e] at this

end ArithmeticResults
