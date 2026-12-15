/- Reading edition
Defines subspaces stable under all semilinear automorphisms and proves that if universal
elements span, any vector of a stable subspace outside another subspace can be replaced by
a universal one.
-/

import P.Arithmetic.A.AutomorphismInvariantSubfield

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3.UniversalDegree

open ArithmeticCore.ValuedFunctionFields

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def BoundedTensorSublattice (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem exists_universal_separating_vector (hSpanTop21 : Submodule.span Ω (semilinearFixedField Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : BoundedTensorSublattice V) {v : F} (hWitness : v ∈ V) (hvNotMemW : v ∉ W) :
    ∃ w ∈ semilinearFixedField Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (semilinearFixedField Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : semilinearFixedField Ω F => (u : F))
  have hex : ∃ n, ∃ c : semilinearFixedField Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : semilinearFixedField Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact hSpanTop21 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have hCombEq : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, hCombEq ▸ hWitness, hCombEq ▸ hvNotMemW⟩
  obtain ⟨c, hSupportCard, hCombMemV2, hCombNotMemW⟩ := Nat.find_spec hex
  have hMinimal : ∀ e : semilinearFixedField Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he hCombMemV => by
    by_contra hCombMemW
    exact Nat.find_min hex he ⟨e, rfl, hCombMemV, hCombMemW⟩
  obtain ⟨u₀, hu0Mem⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact hCombNotMemW (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 hu0Mem
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have hCombBMemV : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ hCombMemV2
  have hCombBNotMemW : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply hCombNotMemW
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, hCombBMemV, hCombBNotMemW⟩
  intro j σ hj
  have hact : ∀ e : semilinearFixedField Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : semilinearFixedField Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have hDEq : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [hDEq, h, map_zero, sub_zero]
  have hCombDEq : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have hCombDMemV : comb d ∈ V := hCombDEq ▸ V.sub_mem (hV j σ hj _ hCombBMemV) hCombBMemV
  have hlt : ∀ e : semilinearFixedField Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← hSupportCard, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have hCombDMemW : comb d ∈ W := by
    refine hMinimal d (hlt d u₀ (hbs ▸ hu0Mem) fun u hu => ?_) hCombDMemV
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [hDEq, hb₁, map_one, sub_self])
  have hDZero : d = 0 := by
    by_contra hNonzero
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hNonzero
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have hEApply : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have hCombMemV : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem hCombBMemV (V.smul_mem _ hCombDMemV)
    have hCombMemW : comb e ∈ W := by
      have hSupportU : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine hMinimal e (hlt e u₁ hSupportU fun u hu => ?_) hCombMemV
      rw [Finsupp.mem_support_iff] at hu
      have hu' := hEApply u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply hCombBNotMemW
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem hCombMemW (W.smul_mem _ hCombDMemW)
  have : j (comb b) - comb b = 0 := by rw [← hCombDEq, hDZero, map_zero]
  exact sub_eq_zero.1 this

end ArithmeticCore.ValuedFunctionFields.Slope3.UniversalDegree
