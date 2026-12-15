/- Reading edition
Constructs theta sections by tracing products over a number-field extension and derives a
tangent height lower bound incorporating the base field discriminant.
-/

import P.Periods.T.TraceProductCoordinateHeightBound
import P.Periods.R.RelativeTraceMinorHeightBounds
import P.Periods.R.RationalThetaTraceAndTangentHeights

namespace PeriodLatticeRealization

open Transcendence.K Height Module NumberField

variable {g M N c c' : ℕ} {K L κ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [Fintype κ] {δ ω : κ → L} {i : L →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} (D : GaloisThetaFamily K L Ω M N) {a : V (Fin g)}
  {p y : LayeredIndex (Fin g) N → L}

private theorem is_section_finset_prod2 {α : Type} {q : ℕ} {F : α → V (Fin g) → ℂ} (h : ∀ s, IsWeightedAutomorphic M Ω q (F s))
    (t : Finset α) : IsWeightedAutomorphic M Ω (t.card * q) fun a => ∏ s ∈ t, F s a := by
  simpa only [Finset.sum_const, smul_eq_mul, Finset.prod_fn] using IsWeightedAutomorphic.abelianProd t (d := fun _ => q) fun s _ => h s

open Classical in
private noncomputable def extendFromNontrivial {β : Type} (J : {s : L ≃ₐ[K] L // s ≠ 1} → β) (b : β) (s : L ≃ₐ[K] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois K L] in
open Classical in
private theorem prod_extendFromNontrivial {β : Type} (F : (L ≃ₐ[K] L) → β → ℂ) (J : {s : L ≃ₐ[K] L // s ≠ 1} → β) (b : β) :
    ∏ s, F s (extendFromNontrivial J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, extendFromNontrivial, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [extendFromNontrivial, dite_eq_right s.2])

namespace GaloisThetaFamily

theorem isSection_conjugate_prod (u : L ≃ₐ[K] L) (J : (L ≃ₐ[K] L) → LayeredIndex (Fin g) N) :
    IsWeightedAutomorphic M Ω (finrank K L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact is_section_finset_prod2 (fun s => D.isSection (u * s) (J s)) _

omit [Fintype κ] in
theorem trace_is_section (i : L →+* ℂ) (δ : κ → L) (v) : IsWeightedAutomorphic M Ω (finrank K L * N ^ 2) (D.trace i δ v) := by
  have h := Finset.sum_induction (s := Finset.univ)
    (fun (u : L ≃ₐ[K] L) a => i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a) (IsWeightedAutomorphic M Ω (finrank K L * N ^ 2))
    (fun _ _ => .add) .topPath fun u _ => zero_add (finrank K L * N ^ 2) ▸ (IsWeightedAutomorphic.const _).mul (D.isSection_conjugate_prod u v.2)
  rwa [Finset.sum_fn] at h

omit [Fintype κ] in
theorem trace_matches_class_value (δ : κ → L) (hp : ∀ s : L ≃ₐ[K] L, LatticeDescription i (s ∘ p) fun b => D.form s b a) :
    LatticeDescription (i.comp (algebraMap K L)) (traceProductCoord K δ p) (D.trace i δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, RingHom.comp_apply, traceProductCoord, trace_eq_sum_automorphisms, map_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def conjugateJetMatrix2 (a : V (Fin g)) (u : L ≃ₐ[K] L) :
    Matrix ((L ≃ₐ[K] L) → LayeredIndex (Fin g) N) (Option (Fin g)) ℂ :=
  firstJetMatrix (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem firstJetMatrix_trace2 (i : L →+* ℂ) (δ : κ → L) (a : V (Fin g)) : firstJetMatrix (D.trace i δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * D.conjugateJetMatrix2 a u v.2 j := by
  ext v j
  exact value_deriv_matrix_weighted_sum (φ := fun u (v : κ × ((L ≃ₐ[K] L) → LayeredIndex (Fin g) N)) x => ∏ s, D.form (u * s) (v.2 s) x)
    (fun u v => (D.isSection_conjugate_prod u v.2).holomorphic) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois K L] in
open Classical in
private theorem exists_jet_minor_eq_tangent2 (hPos22 : CellAssignment Ω) (N₀ : N ≠ 0) (a : V (Fin g)) : ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    rowMinor (D.conjugateJetMatrix2 a 1) (fun t => extendFromNontrivial J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * tangent2 N Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := exists_scale_theta_tangent_minors hPos22 N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (maximal_minors_mul_common_factor (fun b => (D.isSection 1 b).holomorphic)
    (is_section_finset_prod2 (fun s => D.isSection s.1 (J s)) Finset.univ).holomorphic a) I
  rw [show D.form 1 = fun b x => trivialAbelianVariety N Ω ((N : ℝ) • x) b from funext₂ D.formOne, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [conjugateJetMatrix2, firstJetMatrix, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.formOne,
    fun x => prod_extendFromNontrivial fun s b => D.form s b x]

theorem trace_jet_minors_ne_zero (hPos22 : CellAssignment Ω) (h : BoundedTraceDualFamily c δ ω) (N₀ : N ≠ 0) (hN : Even N)
    (ne : ∀ s, ∃ b, D.form s b a ≠ 0) : rowMinor (firstJetMatrix (D.trace i δ) a) ≠ 0 := by
  classical
  choose J hIndexJ using ne
  obtain ⟨e, e₀, he⟩ := D.exists_jet_minor_eq_tangent2 hPos22 N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (even_level_theta_tangent_nonzero N₀ hN Ω hPos22 ((N : ℝ) • a))
  rw [firstJetMatrix_trace2]
  refine h.relative_trace_minors_ne_zero i (Function.ne_iff.2 ⟨fun t => extendFromNontrivial (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => hIndexJ s)) (mul_ne_zero e₀ hI)

theorem trace_tangent_height_lower_bound (hPos22 : CellAssignment Ω) (h : BoundedTraceDualFamily c δ ω) (N₀ : N ≠ 0) (hN : Even N) (theta_height_bound : ThetaTangentHeightBound g N c')
    (hy : LatticeDescription i y (thetaNullValue N Ω)) (hp : ∀ s : L ≃ₐ[K] L, LatticeDescription i (s ∘ p) fun b => D.form s b a) {π}
    (hπ : LatticeDescription (i.comp (algebraMap K L)) π (rowMinor (firstJetMatrix (D.trace i δ) a))) :
    logHeight y / finrank K L - finrank ℚ K * ((c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * Real.log |(discr K : ℝ)|) + (g + 1) * logHeight (traceProductCoord K δ p) ≤ logHeight π := by
  classical
  rw [firstJetMatrix_trace2] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.exists_minor_coords_of_relative_trace i (D.conjugateJetMatrix2 a) hπ
  obtain ⟨e, e₀, he⟩ := D.exists_jet_minor_eq_tangent2 hPos22 N₀ a
  have hx : LatticeDescription i p (trivialAbelianVariety N Ω ((N : ℝ) • a)) := by simpa only [D.formOne] using! hp 1
  choose f f₀ hf using hp
  have t₀ := even_level_theta_tangent_nonzero N₀ hN Ω hPos22 ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [trivialAbelianVariety] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[K] L // s ≠ 1} → LayeredIndex (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => extendFromNontrivial J (I t)) =
      ((∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) * (e * tangent2 N Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → LayeredIndex (Fin g) N) : L := (Y fun t => extendFromNontrivial (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : tangent2 N Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => extendFromNontrivial J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank K L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank K L * logHeight p := by
    have k (s : L ≃ₐ[K] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₁.ne').1 (Computable2.NormBound2.logHeight_div_finrank_map (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[K] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → LayeredIndex (Fin g) N) × (_ → LayeredIndex (Fin g) N)) t => extendFromNontrivial q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀, logHeight_pow] at h₅
  have h₆ := theta_height_bound L i Ω _ y p w hPos22 hy hx ⟨_, div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.log_height_trace_product_coord_le (K := K) p)
    (show (0 : ℝ) ≤ finrank K L * (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  rw [← finrank_mul_finrank ℚ K L] at h₆ h₇ hY ⊢
  push_cast at h₅ h₆ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end GaloisThetaFamily

end PeriodLatticeRealization
