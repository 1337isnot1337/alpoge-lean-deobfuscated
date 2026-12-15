/- Reading edition
Shows that iterates of descended homogeneous maps agree after inclusion up to nonzero
scalars, yielding equivalence of preperiodicity over the two fields.
-/

module
public import P.Arithmetic.D.DescentToGeneratedSubfield
public import P.Arithmetic.H.HomogeneousBinaryLiftScaling

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

namespace PreperiodicUnderDescent

variable {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F}

private theorem coe_eval_eq_eval_map (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    ((eval x p : E) : F) = eval (fun i => (x i : F)) (p.map (algebraMap E F)) := by
  change algebraMap E F (eval x p) = _
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem det_coe_eq_coe_det (u w : Fin 2 → E) :
    wedge3 (fun i => (u i : F)) (fun i => (w i : F)) = ((wedge3 u w : E) : F) := by
  simp [wedge3]

omit [CharZero F] in
private theorem det_smul_smul (a b : F) (u w : Fin 2 → F) :
    wedge3 (a • u) (b • w) = a * b * wedge3 u w := by
  simp only [wedge3, Pi.smul_apply, smul_eq_mul]
  ring

private theorem coe_lift_eq_smul {δ : ℕ} {f : HomogeneousMap2 F δ} {h : HomogeneousMap2 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (x : Fin 2 → E) :
    (fun i => (h.lift x i : F)) = c • f.lift (fun i => (x i : F)) := by
  funext e
  simp only [HomogeneousMap2.lift, Pi.smul_apply, smul_eq_mul]
  rw [coe_eval_eq_eval_map, hf e, eval_mul, eval_C]

private theorem exists_smul_coe_iterate_lift {δ : ℕ} {f : HomogeneousMap2 F δ} {h : HomogeneousMap2 E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (hc : c ≠ 0) (x : Fin 2 → E) :
    ∀ n : ℕ, ∃ a : F, a ≠ 0 ∧
      (fun i => ((h.lift^[n] x) i : F)) = a • f.lift^[n] (fun i => (x i : F))
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨a, ha, hx⟩ := exists_smul_coe_iterate_lift hf hc x n
    refine ⟨c * a ^ δ, mul_ne_zero hc (pow_ne_zero _ ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_lift_eq_smul hf, hx,
      lift_smul_of_homogeneous F δ f a, smul_smul]

private theorem coe_vector_ne_zero_iff (x : Fin 2 → E) : (fun i => (x i : F)) ≠ 0 ↔ x ≠ 0 := by
  refine not_congr ⟨fun h0 => funext fun i => ?_, fun h0 => ?_⟩
  · simpa using congrFun h0 i
  · funext i
    simp [h0]

end PreperiodicUnderDescent

theorem preperiodic_iff_of_descended_forms : PreperiodicUnderDescent := by
  intro F _ _ E δ f h c hc hf x
  unfold HomogeneousMap2.isPreperiodic
  rw [PreperiodicUnderDescent.coe_vector_ne_zero_iff]
  refine and_congr_right' (exists_congr fun i => exists_congr fun j => and_congr_right' ?_)
  obtain ⟨a, ha, hi⟩ := PreperiodicUnderDescent.exists_smul_coe_iterate_lift hf hc x i
  obtain ⟨b, hb, hj⟩ := PreperiodicUnderDescent.exists_smul_coe_iterate_lift hf hc x j
  have key := PreperiodicUnderDescent.det_smul_smul a b (f.lift^[i] fun k => (x k : F))
    (f.lift^[j] fun k => (x k : F))
  rw [← hi, ← hj, PreperiodicUnderDescent.det_coe_eq_coe_det] at key
  have hE : ((wedge3 (h.lift^[i] x) (h.lift^[j] x) : E) : F) = 0 ↔
      wedge3 (h.lift^[i] x) (h.lift^[j] x) = 0 := by simp
  rw [← hE, key]
  simp [ha, hb]

end ArithmeticCore.UniformDegreeBound2
