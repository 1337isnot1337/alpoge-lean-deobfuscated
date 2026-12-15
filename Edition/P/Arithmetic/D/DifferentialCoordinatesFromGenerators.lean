/- Reading edition
Shows differentials of generating coordinates span all Kähler differentials and combines
relation estimates to produce coordinates whose differentials form a basis.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace local_derivations_of_differential_span

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem span_d_eq_top_of_chart_d_mem {X : ImportedModel L K} {b : Fin (X.M + 1)} {n : ℕ} {z : Fin n → K}
    (hgen : ∀ w ∈ X.chart2 b, KaehlerDifferential.D L K w ∈
      Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation L K, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, s, ha, hs, -, rfl⟩ := exists_eq_div_of_mem_chart X b w
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  exact N.add_mem (N.smul_mem _ (N.smul_mem _ (hgen s hs))) (N.smul_mem _ (hgen a ha))

end local_derivations_of_differential_span

theorem local_derivations_of_differential_span : LocalDerivationsOfDifferentialSpan := by
  intro hdiff hgen L K _ _ _ _ X n b q z hStepError hmax hTauSpec
  obtain ⟨τ, hτ⟩ := hStepError
  obtain ⟨hDiffSpec, hDiffProp⟩ := (hdiff L K n).1 τ hτ.1
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D L K (τ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h := congrArg (hDiffSpec a).liftKaehlerDifferential hc
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hDiffProp] using h
  obtain ⟨basis2⟩ : Nonempty (Module.Basis (Fin n) K Ω[K⁄L]) :=
    ⟨Module.Basis.mk hli ((hdiff L K n).2.1 τ hτ).1.ge⟩
  have hc : ∀ w ∈ X.chart2 b, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing2 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i) :=
    fun w hw => hgen L K X n b q z hmax hTauSpec w (mem_local_ring_of_mem_chart q hw)
  have htop := local_derivations_of_differential_span.span_d_eq_top_of_chart_d_mem (b := b) (z := z) fun w hw => by
    obtain ⟨c, -, h⟩ := hc w hw
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hKaehlerIndep : LinearIndependent K (fun i => KaehlerDifferential.D L K (z i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis basis2).symm
  obtain ⟨basis, hbz⟩ : ∃ basis : Module.Basis (Fin n) K Ω[K⁄L],
      ∀ i, basis i = KaehlerDifferential.D L K (z i) :=
    ⟨Module.Basis.mk hKaehlerIndep htop.ge, fun i => Module.Basis.mk_apply hKaehlerIndep htop.ge i⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Derivation L K K,
      ∀ a w, D a w = basis.coord a (KaehlerDifferential.D L K w) :=
    ⟨fun a => (basis.coord a).compDer (KaehlerDifferential.D L K), fun _ _ => rfl⟩
  have hDz : ∀ a i, D a (z i) = if a = i then 1 else 0 := by
    intro a i
    rw [hD, ← hbz, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hDMem : ∀ w ∈ X.chart2 b, ∀ i, D i w ∈ X.localRing2 b q := by
    intro w hw i
    obtain ⟨c, hcMem, h⟩ := hc w hw
    rw [hD, h, map_sum]
    simp_rw [map_smul, ← hD, hDz]
    simpa using hcMem i
  refine ⟨D, ⟨hDz, fun w => ?_⟩, ?_⟩
  · refine (basis.sum_repr (KaehlerDifferential.D L K w)).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbz, hD, Module.Basis.coord_apply]
  · rintro p hpq i w ⟨s, hs, hsEq⟩
    have hs0 := ne_zero_of_notMem hs
    have key : D i w = (s : K)⁻¹ * (D i ((s : K) * w) - w * D i (s : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hw : w ∈ compare_of_coordinate_dependence p := ⟨s, hs, hsEq⟩
    rw [key]
    exact mem_localization_iff_mem_local_ring.1 ((compare_of_coordinate_dependence p).mul_mem (inv_mem_local_ring_of_not_mem_prime hs) ((compare_of_coordinate_dependence p).sub_mem
      (local_ring_antitone hpq (hDMem _ hsEq i))
      ((compare_of_coordinate_dependence p).mul_mem hw (local_ring_antitone hpq (hDMem _ s.2 i)))))

end ArithmeticCore.PluriformRegularity
