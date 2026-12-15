/- Reading edition
Combines many assumed ingredients, including directional rigidity and residue
constructions, into one assembly lemma that yields the target reduction statement for
abelian varieties over number fields.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal

public theorem good_reduction_from_rigidity : ResiduePowersStep := by
  intro K hP hR _ hAux hE hC hT hM hW hS hG F _ _ G s g φ x ν m η t inv fin m₀ hν fix hη
  have hWeak : ∀ {v : Valuation F ℝ≥0} {t}, isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t → hasSharpFrame s g v := fun h =>
    ((K.dual_core_package F s _ g).2 _ _ h).1.imp fun _ h => h.elim fun _ h => h.1
  have uniq : ∀ {v : Valuation F ℝ≥0} {t t'}, isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t → isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t' →
      t ≤ t' := fun h ⟨_, T, ψ, hT, e, e'⟩ => e' ▸ ((K.dual_core_package F s _ g).2 _ _ h).2 T ψ hT.mem e
  refine iSup₂_le fun v' t' => iSup_le fun h' => ENNReal.coe_le_coe.2 ?_
  obtain ⟨𝒞, N, c₁, c₂, norm, ⟨z, hZMem, max⟩, closed⟩ := hM F G s g φ x η v' inv fin (hWeak hη) (hWeak h')
  have symm : ∀ {Φ : Type} [Field Φ] [Algebra AlgebraicNumbers3 Φ] {a b : F →ₐ[AlgebraicNumbers3] Φ}, isCompositumPair a b → isCompositumPair b a := fun h => by
    obtain ⟨d, e⟩ := ((hP F F).2 _ _ _).2.1.1 h
    exact ((hP F F).2 _ _ _).2.1.2 ⟨((hP F F).2 _ _ _).1 d, by rwa [Set.union_comm]⟩
  have conv : G.forallSumTriples fun _ _ _ a b c => ∀ w, IsLocallyDiscreteExtension s w → PreservesOrthonormality s w a b → segmentPoint w a ∈ 𝒞 → segmentPoint w b ∈ 𝒞 →
      N (segmentPoint w a) ≤ N (segmentPoint w c) ∧ (PreservesOrthonormality s w c b ↔ N (segmentPoint w c) = N (segmentPoint w a)) := by
    intro Φ _ _ a b c p e w hw f ha hb
    obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Φ a b (AlgHom.id _ _) inv.1 p
    rw [G.injective _ c (e'.trans e.symm)] at p'
    obtain ⟨t₃, n₃, h₃⟩ := hC F Φ a b c s w g φ x _ _ p p' inv.1 inv.2.1 (inv.2.2 Φ a b c p e) hw f (norm _ ha) (norm _ hb)
    have n := norm _ (closed Φ a b c p e w hw f ha hb)
    rwa [le_antisymm (uniq n₃ n) (uniq n n₃)] at h₃
  have swap : G.forallSumTriples fun _ _ _ a b c => ∀ w, IsLocallyDiscreteExtension s w → PreservesOrthonormality s w a b → segmentPoint w a ∈ 𝒞 → segmentPoint w b = z →
      N z ≤ N (segmentPoint w c) ∧ PreservesOrthonormality s w c a := by
    intro Φ _ _ a b c p e w hw f ha hb
    have := conv Φ b a c (symm p) (e.trans (add_comm _ _)) w hw (‹boundaryConsequencesStatement› F F Φ a b s w ((hR Φ s w).1 hw) f).1
      (hb ▸ hZMem) ha
    rw [hb] at this
    exact ⟨this.1, this.2.2 (le_antisymm (max _ (closed Φ a b c p e w hw f ha (hb ▸ hZMem))) this.1)⟩
  obtain ⟨Φ, _, _, a, b, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨c, e, -⟩ := G.add a b (((hP F F).2 _ _ _).2.1.1 p).1
  obtain ⟨w, weak, hwSpec, hwBound, f⟩ := hE F F Φ a b s g η z p (hWeak hη) ((hR F s z).1 (norm z hZMem).1)
  have hw : IsLocallyDiscreteExtension s w := (hAux F F Φ a b s w weak g p (hwSpec ▸ hWeak hη) f).2 (hwBound ▸ (norm z hZMem).1)
  have cc := closed Φ a b c p e w hw f (hwSpec ▸ c₁) (hwBound ▸ hZMem)
  have free : PreservesOrthonormality s w c b := by
    by_contra no
    obtain ⟨Ω, _, _, w₀, l, l', hzInput, e₁, e₂, hAgree, hData, y, hy⟩ :=
      hW F Φ a b c s w g p weak f (hwSpec ▸ hWeak hη) (hWeak (norm _ cc)) no
    have al : ∀ (k : Φ →ₐ[AlgebraicNumbers3] Ω) (d : F →ₐ[AlgebraicNumbers3] Φ), segmentPoint w₀ k = w → segmentPoint w₀ (k.comp d) = segmentPoint w d :=
      fun k d h => h ▸ rfl
    have small := hS F G s g Ω w₀ (l.comp c) (l'.comp c) z hzInput ((al _ _ e₂).trans (al _ _ e₁).symm)
      (al _ c e₁ ▸ hWeak (norm _ cc)) (hWeak (norm z hZMem)) (fun y h => hData y (e₁ ▸ h)) fun Ψ _ _ a' b' c' p' e' u hu f' ha hb =>
        have hMemC : segmentPoint u a' ∈ 𝒞 := by rwa [ha, al _ c e₁]
        ⟨(swap Ψ a' b' c' p' e' u hu f' hMemC hb).2, hWeak (norm _ (closed Ψ a' b' c' p' e' u hu f' hMemC (hb ▸ hZMem)))⟩
    rw [← G.map_pt, ← G.map_pt, e, map_add, map_add, G.map_pt, G.map_pt, G.map_pt, G.map_pt, hAgree,
      add_sub_add_right_eq_sub] at small
    exact hG F G s g Ω w₀ (l.comp a) (l'.comp a) ν m η m₀ hν fix (hWeak hη) ((al _ _ e₁).trans hwSpec)
      ((al _ _ e₂).trans hwSpec) small y hy
  have eq := (conv Φ a b c p e w hw f (hwSpec ▸ c₁) (hwBound ▸ hZMem)).2.1 free
  rw [hwSpec] at eq
  exact (uniq h' (norm _ c₂)).trans ((max _ c₂).trans (((swap Φ a b c p e w hw f (hwSpec ▸ c₁) hwBound).1.trans eq.le).trans
    (uniq (norm _ c₁) hη)))

end ArithmeticCore.AbelianHeights2.Semistable2
