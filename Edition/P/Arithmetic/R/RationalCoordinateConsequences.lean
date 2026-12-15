/- Reading edition
Shows that a generator of a genus-zero function field has a single simple pole and
separates the other places, and combines this to derive the combined consequences
hypothesis.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module IntermediateField Polynomial WithZero SmoothCurveData Localization5 MilnorWood2
open scoped Classical LaurentSeries

namespace RationalCoordinateConsequences
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem eval_eq_zero_of_near (P : Place2 K L) {t : L} {a : K} (h : P.1 (t - algebraMap K L a) < 1) {q : K[X]} (hq : P.1 (aeval t q) < 1) :
    q.eval a = 0 := by
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  refine residue_representative_unique P (f := aeval t q) ?_ (by simpa using hq)
  have := congrArg (aeval t) e
  simp only [map_sub, map_mul, aeval_C, aeval_X] at this
  rw [this, map_mul]
  exact (mul_le_of_le_one_right' (valuation_aeval_le_one4 P (val_le_one_of_sub_constant_lt_one P h) r)).trans_lt h

theorem pole_properties_of_generator [IsAlgClosed K] [hasGraphSizeBound K L] {t : L} (ht : K⟮t⟯ = ⊤) {x : Place2 K L} (hx : ¬ x.1 t ≤ 1) : x.ord2 t = -1 ∧
    (∀ P ≠ x, P.1 t ≤ 1) ∧ ∀ P ≠ x, ∀ Q ≠ x, P.ev t = Q.ev t → P = Q := by
  obtain ⟨e, e1, e2⟩ := exists_equiv_places_of_generator ht
  have s : ∀ a, (e (some a)).1 (t - algebraMap K L a) < 1 := fun a => by
    have : (e (some a)).ord2 (t - algebraMap K L a) = 1 := by rw [← principal_divisor_apply, e2]; simp
    exact ((e (some a)).order_pos_iff_valuation_lt_one fun c => by simp [c, Place2.ord2] at this).1 (by omega)
  obtain ⟨_ | a, rfl⟩ := e.surjective x
  swap
  · exact (hx (val_le_one_of_sub_constant_lt_one _ (s a))).elim
  refine ⟨e1, fun P hP => ?_, fun P hP Q hQ h => ?_⟩
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    exacts [(hP rfl).elim, val_le_one_of_sub_constant_lt_one _ (s a)]
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    · exact (hP rfl).elim
    obtain ⟨_ | b, rfl⟩ := e.surjective Q
    · exact (hQ rfl).elim
    rw [Place2.ev_eq_of_residue _ (s a), Place2.ev_eq_of_residue _ (s b)] at h
    rw [h]

end RationalCoordinateConsequences
open RationalCoordinateConsequences

theorem genus_zero_model_holds (_h : WithRegularSubalgebra) : CurveHeightHypotheses.GenusZeroModelProperty := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y u f G hf
  obtain ⟨hFieldData, hFieldSpan⟩ := (copy_family_assembly.genus_zero_monic_model F).1 P
  have ht : K⟮ι u⟯ = ⊤ := by
    rw [eq_top_iff, ← G.top, adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ F⟮u⟯ := hf.1 ▸ mem_top
    induction hz using adjoin_induction with
    | mem _ h => exact h ▸ mem_adjoin_simple_self K _
    | algebraMap c => exact G.const c ▸ IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ h h' => exact map_add ι _ _ ▸ add_mem h h'
    | inv _ _ h => exact map_inv₀ ι _ ▸ inv_mem h
    | mul _ _ _ _ h h' => exact map_mul ι _ _ ▸ mul_mem h h'
  obtain ⟨h1, h2, h3⟩ := pole_properties_of_generator ht fun c => hf.2.1 ((G.point u).1 c)
  have ne : ∀ j, y j ≠ x := fun j e => G.pairwise_first_rows_independent.1 ⟨j, e⟩
  have inj : Function.Injective fun j => (y j).ev (ι u) := fun a b e => G.pairwise_first_rows_independent.2 (h3 _ (ne a) _ (ne b) e)
  have hRootEval : ∀ j, aeval ((y j).ev (ι u)) f = 0 := fun j => by
    rw [← eval_map_algebraMap]
    refine eval_eq_zero_of_near (y j) ((y j).valuation_sub_ev_lt_one (h2 _ (ne j))) ?_
    rw [← map_aeval_eq_aeval_map (φ := algebraMap F K) (ψ := ι) (RingHom.ext fun c => (G.const c).symm)]
    exact G.divisor _ ((hf.2.2.2 f).1 dvd_rfl) j
  refine ⟨hFieldData.2 ⟨u, f, hf⟩, mem_riemann_roch_iff_valuation_le.2 fun Q => ?_, h1, inj, fun a => ⟨fun ha => ?_, fun ⟨j, e⟩ => e ▸ hRootEval j⟩⟩
  · rcases eq_or_ne Q x with rfl | c
    · rw [Q.v_eq_sum_V fun c => by simp [c, Place2.ord2] at h1, h1]
      simp
    · simpa [c] using h2 Q c
  · have mem : ∀ b : K, b ∈ (f.aroots K).toFinset ↔ aeval b f = 0 := fun b => by
      simp [hf.2.2.1.ne_zero]
    have : Finset.univ.image (fun j => (y j).ev (ι u)) = (f.aroots K).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        exact (mem _).2 (hRootEval j)
      · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
        refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
        rw [natDegree_map, (hFieldSpan u f hf).2, G.degree]
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 (this ▸ (mem a).2 ha)
    exact ⟨j, e.symm⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses
