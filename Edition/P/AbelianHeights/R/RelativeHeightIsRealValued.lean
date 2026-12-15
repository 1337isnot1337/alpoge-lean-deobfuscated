/- Reading edition
Shows the relative height of a regular imported model is a genuine real number when local
log norms are finite, bounded above, and finitely supported.
-/

module
public import P.AbelianHeights.T.ThetaModelFaltingsHeightFiniteness

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma tsum_to_ennreal_ne_top_of_finite_support {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hfin : (Function.support f).Finite) : ∑' i, (f i).toENNReal ≠ ⊤ := by
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hi
    rw [hi, EReal.toENNReal_zero]]
  exact ENNReal.sum_ne_top.2 fun i _ => EReal.toENNReal_ne_top_iff.2 (htop i)

private lemma exists_real_eq_tsum_pos_sub_neg {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hbot : ∀ i, f i ≠ ⊥) (hfin : (Function.support f).Finite) :
    ∃ r : ℝ, ((∑' i, (f i).toENNReal : ENNReal) : EReal) -
      ((∑' i, (-f i).toENNReal : ENNReal) : EReal) = (r : EReal) := by
  have ha := tsum_to_ennreal_ne_top_of_finite_support f htop hfin
  have hb := tsum_to_ennreal_ne_top_of_finite_support (fun i => -f i)
    (fun i h => hbot i (EReal.neg_eq_top_iff.1 h)) (hfin.subset fun i hi h0 => hi (by simp [h0]))
  refine ⟨(∑' i, (f i).toENNReal).toReal - (∑' i, (-f i).toENNReal).toReal, ?_⟩
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal ha, EReal.coe_ennreal_toReal hb]

theorem rel_height_is_real : heightFiniteOfLocalBounds := by
  intro g L K _ _ _ _ m hreg hbot hc hfin
  obtain ⟨c, -, hcle⟩ := hc
  have htop : ∀ w, m.finLogNorm2 w ≠ ⊤ := fun w =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hcle w)
  obtain ⟨a, ha⟩ := exists_real_eq_tsum_pos_sub_neg m.finLogNorm2 htop hbot hfin
  have hLogHalf : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) =
      ((1 / 2 * Real.log (m.archSqNorm2 s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  refine ⟨-(a + ∑ s : L →+* ℂ, 1 / 2 * Real.log (m.archSqNorm2 s).toReal), ?_⟩
  unfold ImportedTopFormModel.relFaltingsHeight2 ImportedTopFormModel.finLogNormSum2
  rw [ha, Finset.sum_congr rfl fun s _ => hLogHalf s, ← ereal_coe_finset_sum, ← EReal.coe_add,
    ← EReal.coe_neg]

end ArithmeticCore.AbelianHeights2
